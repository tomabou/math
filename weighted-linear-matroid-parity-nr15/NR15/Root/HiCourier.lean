import NR15.Root.HiAgain
import NR15.Flag.Auxiliary

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Courier
open NR53.Branched NR53.Phys NR53.Front NR53.Skew NR53.Repair
open NR15.Flag.Aux NR15.Root.High.Logbook Matrix
variable {F : Type} [Field F] [DecidableEq F] {n d : ℕ} {i j : Fin n}
  {C G D : Matrix (Fin n) (Fin n) F} {x y : Fin n → F}
  {c : Mem F} {S : Set (Fin n)} {π : Table F} {Z : ℕ → Fin n → F}

def change (G : Matrix (Fin n) (Fin n) F) :=
  Matrix.toLin' (G⁻¹)ᵀ

theorem changed (G : Matrix (Fin n) (Fin n) F) (x : Fin n → F) :
    change G x = x ᵥ* G⁻¹ := by rw [change,toLin'_apply,mulVec_transpose]

theorem unit_right (e : IsUnit G) : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp e)
theorem unit_left (e : IsUnit G) : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp e)

theorem fixes (e : IsUnit G) (h : G i = axis F i) :
    change G (axis F i) = axis F i := by
  have q : axis F i ᵥ* G = axis F i := by
    ext j
    rw [vecMul,axis_dot]
    exact congrFun h j
  have r := congrArg (· ᵥ* G⁻¹) q
  rw [vecMul_vecMul,unit_right e,vecMul_one] at r
  exact (changed G _).trans r.symm

theorem raw_left (e : IsUnit G) :
    change G x ᵥ* transport G C = G *ᵥ (x ᵥ* C) := by
  rw [changed,Repair.transport,← vecMul_vecMul,← vecMul_vecMul,vecMul_vecMul x G⁻¹ G,
    unit_left e,vecMul_one,vecMul_transpose]

theorem raw_right (e : IsUnit G) :
    transport G C *ᵥ change G x = G *ᵥ (C *ᵥ x) := by
  rw [changed,Repair.transport,← mulVec_mulVec,mulVec_transpose,vecMul_vecMul,
    unit_left e,vecMul_one,mulVec_mulVec]

theorem raw_pair (e : IsUnit G) :
    change G x ⬝ᵥ transport G C *ᵥ change G y = x ⬝ᵥ C *ᵥ y := by
  rw [raw_right e,dotProduct_mulVec,changed,vecMul_vecMul,unit_left e,vecMul_one]

def Supported (c : Mem F) (x : Fin n → F) := ∀ i, x i ≠ 0 → c i.val = 0

theorem trim_left (a : Supported c x) (j : Fin n) :
    (x ᵥ* cut c C) j = if c j.val = 0 then (x ᵥ* C) j else 0 := by
  simp only [vecMul,dotProduct,cut,Matrix.of_apply]
  split
  next q =>
    apply sum_congr rfl
    intro i _
    by_cases m : x i = 0
    · simp [m]
    rw [ite_eq_left ⟨a i m,q⟩]
  next q => simp [q]

theorem trim_right (a : Supported c x) (i : Fin n) :
    (cut c C *ᵥ x) i = if c i.val = 0 then (C *ᵥ x) i else 0 := by
  simp only [mulVec,dotProduct,cut,Matrix.of_apply]
  split
  next q =>
    apply sum_congr rfl
    intro j _
    by_cases m : x j = 0
    · simp [m]
    rw [ite_eq_left ⟨q,a j m⟩]
  next q => simp [q]

theorem trim_pair (a : Supported c x) (b : Supported c y) :
    x ⬝ᵥ cut c C *ᵥ y = x ⬝ᵥ C *ᵥ y := by
  unfold dotProduct
  apply sum_congr rfl
  intro i _
  by_cases m : x i = 0
  · simp [m]
  rw [trim_right b,ite_eq_left (a i m)]

theorem witness (e : change G x i ≠ 0) : ∃ j, x j ≠ 0 ∧ G⁻¹ j i ≠ 0 := by
  rw [changed,vecMul,dotProduct] at e
  by_contra! h
  apply e
  exact sum_eq_zero fun j _ => by
    by_cases a : x j = 0
    · simp [a]
    simp [h j a]

open NR15.Flag
abbrev Mix (F : Type) := Mem (ℕ × F × F)
variable {a : Mix F}
structure Status (G : Matrix (Fin n) (Fin n) F) (c : Mem F) (S : Set (Fin n))
    (d : ℕ) (a : Mix F) : Prop where
  unit : IsUnit G
  own : ∀ i ∈ S, ∀ j, G⁻¹ i j ≠ 0 → c j.val = 0 ∧ (j.val < d ↔ i.val < d)
  form : ∀ i : Fin n, ∀ x : Fin n → F, ∀ u : Mem F,
    (∀ j : Fin n, (i.val < d → j.val < d) → u j.val = x j) →
    (a i.val).2.1 * u i.val + (a i.val).2.2 * u (a i.val).1 = (G *ᵥ x) i

def line (a : Mix F) (c : Mem F) (u : Mem F) (i : ℕ) :=
  if c i = 0 then (a i).2.1 * u i + (a i).2.2 * u (a i).1 else 0

def amend (n d : ℕ) (a : Mix F) (c : Mem F) (π : Table F) : Table F :=
  (π.1,rectangle (Aux.height π) n (fun i => line a c (Aux.left π i)),
    rectangle d (Aux.width π) (fun i k => line a c (fun j => Aux.right π j k) i),Aux.square π)

namespace Status
variable (v : Status G c S d a)
include v

theorem moves (m : ∀ j, x j ≠ 0 → j ∈ S) : Supported c (change G x) := by
  intro i l
  obtain ⟨j,q,b⟩ := witness l
  exact (v.own j (m _ q) i b).1

theorem delivers (u : Aux.Stored C d Z π) (s : Aux.Supported π Z S) :
    Updated (cut c (Repair.transport G C)) d (change G) Z π (amend n d a c π) := by
  refine ⟨rfl,u.size,?_,?_,?_,?_⟩
  · intro k t i e
    obtain ⟨j,q,b⟩ := witness e
    exact (v.own j (s k t j q) i b).2.trans (u.color k t j q)
  · intro k h j
    change k < Aux.height π at h
    dsimp only [Aux.left,amend,Function.comp_apply]
    rw [rectangle_in _ h j.isLt,line,trim_left (v.moves (s _ (h.trans_le u.size))),raw_left v.unit,
      v.form j (Z k ᵥ* C) _ (fun m _ => u.left k h m)]
  · intro i h k q
    change k < Aux.width π at q
    dsimp only [Aux.right,amend,Function.comp_apply]
    rw [rectangle_in _ h q,line,trim_right (v.moves (s _ q)),raw_right v.unit,
      v.form i (C *ᵥ Z k) (fun j => π.2.2.1 j k) (fun m e => u.right m (e h) k q)]
  intro k h l q
  change Aux.square π k l = change G (Z k) ⬝ᵥ _ *ᵥ change G (Z l)
  rw [trim_pair (v.moves (s _ (h.trans_le u.size))) (v.moves (s _ q)),raw_pair v.unit]
  exact u.square _ h _ q

end Status
end Courier
end NR15.Root.High
