import NR15.Dune.Retain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Dawn

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}


def Mask (r : Layer F n) (f : Mem Bool) :=
  ∀ i : Fin n, f i.val = true ↔ 0 < r.hours i

def quiet (f : Mem Bool) (v : Grid F) : Grid F :=
  fun i j => if f i then v i j else 0

def label (r : Layer F n) (f : Mem Bool) (z : Cabinet F) (i : Fin n) :=
  (r.top i,if f i.val then r.top i else currentPin n z i)

theorem same (t : label r f z i = label r f z j) : r.top i = r.top j :=
  congrArg Prod.fst t

theorem Mask.up (g : Mask r f) (t : r.top i = r.top j) : f i.val = f j.val :=
  Bool.eq_iff_iff.mpr ((g i).trans ((by rw [r.equal _ _ t] : 0 < r.hours i ↔ 0 < r.hours j).trans
    (g j).symm))

theorem Mask.pair (g : Mask r f) (u : f i.val = true) (t : r.top i = r.top j) :
    label r f z i = label r f z j := by simp [label,← g.up t,u,t]

theorem Mask.unite (g : Mask r f) (a : currentPin n z = Wedge.home A) (t : Groups r.top A) :
    Groups (label r f z) A := by
  intro i j u
  have y := t _ _ u
  simp only [label,g.up y,a,(home_iff _ ..).mpr u,y]

theorem Mask.off (g : Mask r f) (t : label r f z i = label r f z j) (p : f i.val = false) :
    currentPin n z i = currentPin n z j := by
  have v := congrArg Prod.snd t
  simpa only [label,← g.up (same t),p,Bool.false_eq_true,ite_false] using v

theorem Mask.split (g : Mask r f) (t : r.top i = r.top j)
    (p : label r f z i ≠ label r f z j) :
    r.hours i = 0 ∧ r.hours j = 0 ∧ currentPin n z i ≠ currentPin n z j := by
  have a : f i.val ≠ true := fun u => p (g.pair u t)
  have y := Nat.eq_zero_of_not_pos (mt (g i).mpr a)
  rw [← r.equal _ _ t]
  exact ⟨y,y,fun b => p (by simp [label,g.up t,b,t])⟩


end NR15.Dawn
