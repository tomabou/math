import Mathlib.Combinatorics.Hall.Finite
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Input and output specifications

A table is accessed by row and column. Internally, each solution uses up to `r`
labels with empty slots. Readout converts it to an array of membership
flags. Finite sets describe the specification.
-/
namespace WLMI
open Finset
variable {K : Type u} [Field K] {r n : ℕ}

abbrev Tab (K : Type u) (r n : ℕ) := Fin r → Fin n → K
abbrev Lab (r n : ℕ) := Fin r → Option (Fin n)
abbrev Side (K : Type) (r n : ℕ) := Tab K r n × Lab r n
abbrev Pair (K : Type) (r n : ℕ) := Side K r n × Side K r n
abbrev Wt (n : ℕ) := Fin n → ℝ
abbrev Prices (r : ℕ) := Wt r × Wt r
abbrev State (K : Type) (r n : ℕ) := Pair K r n × Prices r
abbrev Input (K : Type u) (r n : ℕ) := Tab K r n × Tab K r n × Wt n

def picked (a : Lab r n) : Finset (Fin n) :=
  univ.filter fun e => ∃ i, a i = some e

@[simp] theorem mem_picked {a : Lab r n} {e : Fin n} :
    e ∈ picked a ↔ ∃ i, a i = some e := by simp [picked]

def wt (w : Wt n) (s : Finset (Fin n)) : ℝ := ∑ e ∈ s, w e

def Indep (A : Tab K r n) (s : Finset (Fin n)) : Prop :=
  LinearIndependent K (fun e : s => fun i => A i e.val)

def Common (A B : Tab K r n) (s : Finset (Fin n)) : Prop := Indep A s ∧ Indep B s

def Best (A B : Tab K r n) (w : Wt n) (s : Finset (Fin n)) : Prop :=
  Common A B s ∧ ∀ t, Common A B t → t.card = s.card → wt w t ≤ wt w s

def Largest (A B : Tab K r n) (w : Wt n) (s : Finset (Fin n)) : Prop :=
  Best A B w s ∧ ∀ t, Common A B t → t.card ≤ s.card

def FreeBest (A B : Tab K r n) (w : Wt n) (s : Finset (Fin n)) : Prop :=
  Common A B s ∧ ∀ t, Common A B t → wt w t ≤ wt w s

/-- Any enumeration of the chosen columns is allowed. -/
def Basis (A B : Tab K r n) (s : Finset (Fin n)) : Prop :=
  ∃ b : Fin r ≃ s,
    (Matrix.of (fun i j => A i (b j).val)).det *
    (Matrix.of (fun i j => B i (b j).val)).det ≠ 0

def Solution (A B : Tab K r n) (w : Wt n) : Option (Lab r n) → Prop
  | none => ¬ ∃ s, Basis A B s
  | some a => Basis A B (picked a) ∧ ∀ t, Basis A B t → wt w t ≤ wt w (picked a)

abbrev Output (r n : ℕ) := Option (Lab r n) × Lab r n × Lab r n

def Correct (p : Input K r n) (out : Output r n) : Prop :=
  Solution p.1 p.2.1 p.2.2 out.1 ∧
  Largest p.1 p.2.1 p.2.2 (picked out.2.1) ∧
  FreeBest p.1 p.2.1 p.2.2 (picked out.2.2)

theorem det_iff {A : Tab K r n} {s : Finset (Fin n)} (b : Fin r ≃ s) :
    (Matrix.of (fun i j => A i (b j).val)).det ≠ 0 ↔ Indep A s := by
  rw [← Matrix.nonsingular_iff_det_ne_zero, ← Matrix.linearIndependent_col_iff]
  constructor
  · intro h
    have hb := h.comp b.symm b.symm.injective
    change LinearIndependent K (fun e : s => fun i => A i (b (b.symm e)).val) at hb
    simpa [Indep] using hb
  · intro h
    exact LinearIndependent.comp h b b.injective

theorem basis_iff {A B : Tab K r n} {s : Finset (Fin n)} :
    Basis A B s ↔ Common A B s ∧ s.card = r := by
  constructor
  · rintro ⟨b, h⟩
    exact ⟨⟨(det_iff b).mp (left_ne_zero_of_mul h),
      (det_iff b).mp (right_ne_zero_of_mul h)⟩, by simpa using (Fintype.card_congr b).symm⟩
  · rintro ⟨⟨ha,hb⟩, hs⟩
    let b : Fin r ≃ s := Fintype.equivOfCardEq (by simp [hs])
    exact ⟨b, mul_ne_zero ((det_iff b).mpr ha) ((det_iff b).mpr hb)⟩

theorem Indep.card_le {A : Tab K r n} {s : Finset (Fin n)} (h : Indep A s) :
    s.card ≤ r := by
  simpa [Module.finrank_pi] using (LinearIndependent.fintype_card_le_finrank h)

theorem Indep.test {A : Tab K r n} {s : Finset (Fin n)} :
    Indep A s ↔ ∀ c : s → K, (∀ i, ∑ e : s, c e * A i e.val = 0) → ∀ e, c e = 0 := by
  simp only [Indep, Fintype.linearIndependent_iff, funext_iff, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply]

/-- A support injection into the rows for every independent family.
The matching here is solely a proof witness. -/
theorem Indep.support {A : Tab K r n} {s : Finset (Fin n)} (h : Indep A s) :
    ∃ f : s → Fin r, Function.Injective f ∧ ∀ e, A (f e) e.val ≠ 0 := by
  classical
  let t := fun e : s => univ.filter fun i => A i e.val ≠ 0
  suffices ∀ u : Finset s, u.card ≤ (u.biUnion t).card by
    obtain ⟨f, hf, ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp this
    exact ⟨f, hf, fun e => (mem_filter.mp (ht e)).2⟩
  intro u
  let v := u.biUnion t
  have hi : LinearIndependent K (fun e : u => fun i : v => A i.val e.val.val) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    apply Fintype.linearIndependent_iff.mp (LinearIndependent.comp h
      (fun e : u => e.val) Subtype.val_injective) c
    funext i
    by_cases hv : i ∈ v
    · have hi := congrFun hc (⟨i,hv⟩ : v)
      simpa only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using hi
    · simp only [Finset.sum_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      apply sum_eq_zero
      intro e _
      have hz : A i e.val.val = 0 := by
        by_contra hn
        exact hv (mem_biUnion.mpr ⟨e.val, e.property, mem_filter.mpr ⟨mem_univ i, hn⟩⟩)
      rw [hz, mul_zero]
  simpa only [Fintype.card_coe, Module.finrank_pi] using hi.fintype_card_le_finrank

end WLMI
