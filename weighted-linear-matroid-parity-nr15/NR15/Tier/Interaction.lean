import NR15.Tier.Reassign
import NR15.Tier.Paths
import Mathlib.Data.Fintype.Powerset

/-!
Interaction matrices for the active-row argument. Each block records
only an algebraic outer-product decomposition and its leading labels.
The first-price identities refer to explicit finite sums.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Active
open Finset Factorization Incidence

variable {I F : Type} [DecidableEq I] [Field F]

abbrev Label (I : Type) := Finset I
abbrev Edge (I : Type) := Label I × Label I
abbrev Pieces (I F : Type) := Label I → Atom (Label I) F

def endpoint (e : Edge I) (b : Bool) : Label I := if b then e.2 else e.1

structure Data (I F : Type) where
  key : Label I → ℤ
  col : Label I → Bool
  val : I → Label I → Label I → F
  good : Set (Label I)

namespace Data
variable (a : Data I F)

def amount (d : Finset I) (x y : Label I) : F := ∑ i ∈ d, a.val i x y

def price (e : Edge I) := a.key e.1 + a.key e.2

def FirstAt (d : Finset I) (p : ℤ) :=
  ∀ x y, a.key x + a.key y < p → a.amount d x y = 0

structure Certificate (d : Finset I) (s : Finset (Label I)) : Prop where
  number : s.card = 2*d.card
  good : ∀ x ∈ s, x ∈ a.good
  agree : ∀ x ∈ s, ∀ y ∈ s, ∀ i, i ∉ d → (i ∈ x ↔ i ∈ y)
  bound : Bound a.col d s
  factors : ∃ f : Pieces I F, Owns a.key a.col s f ∧ Value s f = a.amount d
  travel : Route d s

def Ready (d : Finset I) : Prop := ∃ s, a.Certificate d s

variable [Fintype I]

def layer (p : ℤ) := (univ : Finset (Edge I)).filter (fun e => a.price e = p)

structure Laws : Prop where
  strict : Function.Injective a.key
  ties : ∀ e f, a.price e = a.price f → ∀ i,
    (bits e.1 i).toNat + (bits e.2 i).toNat = (bits f.1 i).toNat + (bits f.2 i).toNat
  roles : ∀ i x y, a.val i x y ≠ 0 → a.col x = false ∧ a.col y = true
  balanced : ∀ i p, ∑ e ∈ a.layer p, a.val i e.1 e.2 = 0
  zero : ∀ x y, a.amount univ x y = 0
  linked : ∀ d : Finset I, d.Nonempty → d ≠ univ → ∃ x y, a.amount d x y ≠ 0
  leading : ∀ d x y, a.FirstAt d (a.key x + a.key y) →
    a.amount d x y ≠ 0 → x ∈ a.good ∧ y ∈ a.good

variable {a} {p : ℤ} {d : Finset I} {s : Finset (Label I)} {x y : Label I}

theorem Laws.sides (h : a.Laws) (n : a.amount d x y ≠ 0) :
    a.col x = false ∧ a.col y = true := by
  obtain ⟨i,_,q⟩ := exists_ne_zero_of_sum_ne_zero n
  exact h.roles i x y q

theorem Laws.balance (h : a.Laws) (d : Finset I) (p : ℤ) :
    ∑ e ∈ a.layer p, a.amount d e.1 e.2 = 0 := by
  simp only [amount]
  rw [sum_comm]
  exact sum_eq_zero (fun i _ => h.balanced i p)

theorem Laws.other (h : a.Laws) (e : Edge I) (hp : a.price e = p)
    (n : a.amount d e.1 e.2 ≠ 0) :
    ∃ f : Edge I, a.price f = p ∧ f ≠ e ∧ a.amount d f.1 f.2 ≠ 0 := by
  obtain ⟨f,hf,q,t⟩ := collision (g := fun t => a.amount d t.1 t.2)
    (h.balance d p) (z := e) (mem_filter.mpr ⟨mem_univ _,hp⟩) n
  exact ⟨f,(mem_filter.mp hf).2,q,t⟩

theorem Laws.edge_unique (h : a.Laws) (e f : Edge I) {b c : Bool}
    (ne : a.amount d e.1 e.2 ≠ 0) {u : Finset I} (nf : a.amount u f.1 f.2 ≠ 0)
    (cost : a.price e = a.price f) (eq : endpoint e b = endpoint f c) : e = f := by
  obtain ⟨l,r⟩ := h.sides ne
  obtain ⟨t,v⟩ := h.sides nf
  have left (g : e.1 = f.1) : e = f := by
    apply Prod.ext g
    apply bits_inj
    funext i
    have q := h.ties e f cost i
    rw [g] at q
    have z := Nat.add_left_cancel q
    cases a₁ : bits e.2 i <;> cases a₂ : bits f.2 i <;> simp_all
  have right (g : e.2 = f.2) : e = f := by
    apply Prod.ext _ g
    apply bits_inj
    funext i
    have q := h.ties e f cost i
    rw [g] at q
    have z := Nat.add_right_cancel q
    cases a₁ : bits e.1 i <;> cases a₂ : bits f.1 i <;> simp_all
  cases b <;> cases c
  · exact left eq
  · exact False.elim (Bool.noConfusion (l.symm.trans ((congrArg a.col eq).trans v)))
  · exact False.elim (Bool.noConfusion (r.symm.trans ((congrArg a.col eq).trans t)))
  · exact right eq

theorem Certificate.adapt (r : a.Certificate d s) (h : a.Laws) (first : a.FirstAt d p) :
    ∃ f : Pieces I F, Owns a.key a.col s f ∧ Value s f = a.amount d ∧
      ∀ e : Edge I, a.price e = p → a.amount d e.1 e.2 ≠ 0 →
        ∃ b : Bool, endpoint e b ∈ s ∧ Lead a.key (f (endpoint e b)).r e.1 ∧
          Lead a.key (f (endpoint e b)).c e.2 := by
  obtain ⟨f,own,e⟩ := r.factors
  obtain ⟨g,t,j,u⟩ := Factorization.clear h.strict own p (by rw [e]; exact first)
  have eq := j.trans e
  refine ⟨g,t,eq,?_⟩
  intro m hp n
  have q : First a.key s g m.1 m.2 := by
    intro i k a
    exact u i k (a.trans_eq hp)
  rw [← eq] at n
  obtain ⟨z,hz,nz⟩ := exists_ne_zero_of_sum_ne_zero n
  have l := q.leading hz nz
  rcases q.hit t h.strict hz nz with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨false,hz,l⟩
  · exact ⟨true,hz,l⟩

end Data
end NR15.Tier.Active
