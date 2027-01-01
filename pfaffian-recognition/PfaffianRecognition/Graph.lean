import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-!
# Ordered graphs, matchings and binary equations

An edge list uses the smaller endpoint first and has no repeated edges.
A perfect matching is its partner permutation. The homogeneous equation
has one coordinate for crossings, one for the common sign, and one per
edge. Only the first coordinate must be one for an actual orientation.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian

abbrev Graph (n m : ℕ) := Fin m → Fin n × Fin n
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Bit := ZMod 2
abbrev Ix (m : ℕ) := Option (Option (Fin m))
abbrev Bits (m : ℕ) := Ix m → Bool
abbrev Direction (m : ℕ) := Fin m → Bool

variable {n m : ℕ} {G : Graph n m} {σ τ : Perm n} {e f : Fin m} {i j : Fin n}

/-- Canonical endpoint order, with the edge list in any order. -/
structure Simple (G : Graph n m) : Prop where
  ordered (e : Fin m) : (G e).1 < (G e).2
  unique : Function.Injective G

def Joins (G : Graph n m) (e : Fin m) (i j : Fin n) : Prop :=
  G e = (i,j) ∨ G e = (j,i)

instance (G : Graph n m) (e : Fin m) (i j : Fin n) : Decidable (Joins G e i j) :=
  inferInstanceAs (Decidable (G e = (i,j) ∨ G e = (j,i)))

def Perfect (G : Graph n m) (σ : Perm n) : Prop :=
  σ⁻¹ = σ ∧ ∀ i, ∃ e, Joins G e i (σ i)

def Uses (G : Graph n m) (σ : Perm n) (e : Fin m) : Prop :=
  σ (G e).1 = (G e).2

instance (G : Graph n m) (σ : Perm n) (e : Fin m) : Decidable (Uses G σ e) :=
  inferInstanceAs (Decidable (σ (G e).1 = (G e).2))

/-- Each crossing is counted exactly once in a sum over ordered pairs. -/
def Cross (G : Graph n m) (e f : Fin m) : Prop :=
  (G e).1 < (G f).1 ∧ (G f).1 < (G e).2 ∧ (G e).2 < (G f).2

instance (G : Graph n m) (e f : Fin m) : Decidable (Cross G e f) := by
  unfold Cross
  infer_instance

lemma Cross.ne (h : Cross G e f) : e ≠ f := fun a => (ne_of_lt h.1) (a ▸ rfl)

def Clash (G : Graph n m) (e f : Fin m) : Prop :=
  e ≠ f ∧ ((G e).1 = (G f).1 ∨ (G e).1 = (G f).2 ∨
            (G e).2 = (G f).1 ∨ (G e).2 = (G f).2)

instance (G : Graph n m) (e f : Fin m) : Decidable (Clash G e f) := by
  unfold Clash
  infer_instance

lemma Simple.endpoints (h : Simple G) (e : Fin m) : (G e).1 ≠ (G e).2 :=
  (h.ordered e).ne

lemma Joins.symm (a : Joins G e i j) : Joins G e j i := Or.symm a

lemma Joins.ne (a : Joins G e i j) (h : Simple G) : i ≠ j := by
  have := h.endpoints e
  rintro rfl
  rcases a with a|a <;> simp [a] at this

lemma Joins.unique (a : Joins G e i j) (b : Joins G f i j) (h : Simple G) : e = f := by
  have s := h.ordered e
  have t := h.ordered f
  apply h.unique
  rcases a with a|a <;> rcases b with b|b <;> simp only [a,b] at * <;> first | rfl | omega

lemma Perfect.twice (a : Perfect G σ) (v : Fin n) : σ (σ v) = v := by
  exact (congrArg (fun t : Perm n => t (σ v)) a.1.symm).trans (σ.symm_apply_apply v)

lemma Perfect.used (h : Perfect G σ) (a : Joins G e i (σ i)) : Uses G σ e := by
  rcases a with a|a
  · simp [Uses,a]
  · simp [Uses,a,h.twice]

lemma Perfect.partner (h : Perfect G σ) (a : Uses G σ e)
    (b : Joins G e i j) : σ i = j := by
  unfold Uses at a
  rcases b with b|b
  · simpa [b] using a
  · simp only [b] at a
    rw [← a,h.twice]

lemma Perfect.eq_of_subset (p : Perfect G σ) (q : Perfect G τ)
    (h : ∀ e, Uses G σ e → Uses G τ e) : σ = τ := by
  apply Equiv.ext
  intro i
  obtain ⟨e,a⟩ := p.2 i
  exact (q.partner (h e (p.used a)) a).symm

lemma Perfect.disjoint (p : Perfect G σ) (h : Simple G) (a : Uses G σ e)
    (b : Uses G σ f) : ¬Clash G e f := by
  have a' : σ (G e).2 = (G e).1 := by rw [← show σ (G e).1 = (G e).2 from a,p.twice]
  have b' : σ (G f).2 = (G f).1 := by rw [← show σ (G f).1 = (G f).2 from b,p.twice]
  unfold Uses at a b
  rintro ⟨ne,c⟩
  apply ne
  have se := h.ordered e
  have sf := h.ordered f
  apply h.unique
  rcases c with eq|eq|eq|eq
  · exact Prod.ext eq (by rw [← a,eq,b])
  · rw [eq,b'] at a
    omega
  · rw [eq,b] at a'
    omega
  · exact Prod.ext (by rw [← a',eq,b']) eq

lemma Joins.common (a : Joins G e i j) (b : Joins G f i (σ i))
    (ne : e ≠ f) : Clash G e f := by
  refine ⟨ne,?_⟩
  rcases a with a|a <;> rcases b with b|b <;> simp [a,b]

def digit (b : Bool) : Bit := if b then 1 else 0
def unpack (u : Bits m) : Ix m → Bit := fun i => digit (u i)
def orient (u : Bits m) : Direction m := fun e => u (some (some e))
def assignment (b : Direction m) (s : Bool) : Bits m
  | none => true
  | some none => s
  | some (some e) => b e

@[simp] lemma digit_false : digit false = 0 := rfl
@[simp] lemma digit_true : digit true = 1 := rfl

theorem binary (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

theorem digit_surj (x : Bit) : ∃ b, digit b = x := by
  rcases binary x with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

lemma digit_xor (a b : Bool) : digit (a ^^ b) = digit a + digit b := by
  cases a <;> cases b <;> decide

def cr (G : Graph n m) (σ : Perm n) : Bit :=
  ∑ e, ∑ f, if Cross G e f ∧ Uses G σ e ∧ Uses G σ f then 1 else 0

/-- Parity of the oriented perfect-matching permutation. -/
def parity (G : Graph n m) (σ : Perm n) (b : Direction m) : Bit :=
  cr G σ + ∑ e, if Uses G σ e then digit (b e) else 0

def IsPfaffian (G : Graph n m) (b : Direction m) : Prop :=
  ∀ σ τ, Perfect G σ → Perfect G τ → parity G σ b = parity G τ b

def Recognizable (G : Graph n m) : Prop := ∃ b, IsPfaffian G b

def constraint (G : Graph n m) (σ : Perm n) : Ix m → Bit
  | none => cr G σ
  | some none => 1
  | some (some e) => if Uses G σ e then 1 else 0

def dot {ι : Type} [Fintype ι] (v w : ι → Bit) : Bit := ∑ i, v i * w i

def residual (G : Graph n m) (σ : Perm n) (u : Bits m) : Bit :=
  dot (constraint G σ) (unpack u)

def Solves (G : Graph n m) (u : Bits m) : Prop := ∀ σ, Perfect G σ → residual G σ u = 0

lemma residual_eq (G : Graph n m) (σ : Perm n) (u : Bits m) :
    residual G σ u = cr G σ * digit (u none) +
      (digit (u (some none)) + ∑ e, if Uses G σ e then digit (orient u e) else 0) := by
  simp [residual,dot,Fintype.sum_option,constraint,unpack,orient,ite_mul]

lemma residual_assignment (G : Graph n m) (σ : Perm n) (b : Direction m) (s : Bool) :
    residual G σ (assignment b s) = parity G σ b + digit s := by
  rw [residual_eq,parity]
  simp [orient,assignment,add_comm,add_left_comm]

lemma solves_assignment (G : Graph n m) (b : Direction m) (s : Bool) :
    Solves G (assignment b s) ↔ ∀ σ, Perfect G σ → parity G σ b = digit s := by
  simp only [Solves,residual_assignment,add_eq_zero_iff_eq_neg,CharTwo.neg_eq]

theorem orientation_iff (G : Graph n m) (b : Direction m) :
    IsPfaffian G b ↔ ∃ s, Solves G (assignment b s) := by
  constructor
  · intro h
    by_cases ex : ∃ σ, Perfect G σ
    · obtain ⟨σ,p⟩ := ex
      obtain ⟨s,t⟩ := digit_surj (parity G σ b)
      exact ⟨s,(solves_assignment G b s).mpr fun τ q => (h τ σ q p).trans t.symm⟩
    · exact ⟨false,fun σ p => (ex ⟨σ,p⟩).elim⟩
  · rintro ⟨s,t⟩ σ τ p q
    have h := (solves_assignment G b s).mp t
    exact (h σ p).trans (h τ q).symm

lemma orientation_of_solves {u : Bits m} (a : u none = true) (h : Solves G u) :
    IsPfaffian G (orient u) := by
  have e : assignment (orient u) (u (some none)) = u := by
    funext i
    rcases i with _|(_|i)
    · exact a.symm
    · rfl
    · rfl
  exact (orientation_iff _ _).mpr ⟨_,e.symm ▸ h⟩

end Pfaffian
