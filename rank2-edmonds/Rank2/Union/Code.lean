import Rank2.Union.Budget
import Rank2.Large.Flow

/-! A scalar test decides a change, which is only carried out on a strict drop. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m
namespace Flat
variable {H H' : Flat m K} {t : Ends m} {d : Change m} {a b i j : Line m}
    {g : Gauge K} {h : ℕ}
open Large Large.Flow Code
open Internal (Cost Low)
variable [DecidableEq K]

abbrev Weights (m : ℕ) := Table (Line m) Scalar
abbrev Arg (m : ℕ) := Both (Weights m) Scalar

def prod (t : Ends m) : Code (Arg m) Scalar := .mul .snd (atIdx .fst t.r)
def same (t : Ends m) : Code (Arg m) Flag := .isZero (.sub (atIdx .fst t.l) (prod t))
def multiplier (t : Ends m) (d : Change m) : Code (Arg m) Scalar :=
  if d.off then .lit false else .divide (prod t) (atIdx .fst t.l)
def patch (s : Route m) (t : Ends m) (d : Change m) : Code (Arg m) (Weights m) :=
  .tab fun i => if s.root i = d.i then .mul (atIdx .fst i) (multiplier t d) else atIdx .fst i

structure Ready (g : Gauge K) (h : ℕ) (H : Flat m K) (t : Ends m) (c : K) : Prop where
  valid : H.Valid
  width : H.Width g h
  coeff : height g c ≤ h
  linked : t.link = true ↔ c ≠ 0

theorem Ready.left (a : Ready g h H t c) :
    Cost g (.fst : Code (Arg m) (Weights m)) (H.wt,c) H.wt 0 (cap m h) :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,a.width.low a.valid⟩

theorem Ready.right (a : Ready g h H t c) :
    Cost g (.snd : Code (Arg m) Scalar) (H.wt,c) c 0 h :=
  ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,a.coeff⟩

theorem Ready.times (a : Ready g h H t c) :
    Cost g (prod t) (H.wt,c) (c*H.wt t.r) 3 (h+cap m h+3) :=
  a.right.mul (a.left.get t.r)

theorem Ready.test (a : Ready g h H t c) :
    ∃ v, Cost g (same t) (H.wt,c) v 7 (tax m h) ∧ H.Checks t c v := by
  refine ⟨_,((a.left.get t.l).sub a.times).test.weaken le_rfl (by unfold tax; omega),a.linked,?_⟩
  simp only [decide_eq_true_eq,sub_eq_zero]

theorem Ready.mul (a : Ready g h H t c) (d : Change m) :
    Cost g (multiplier t d) (H.wt,c) (H.factor t c d) 7 (h+2*cap m h+6) := by
  unfold multiplier factor
  cases d.off
  · exact (a.times.divide (a.left.get t.l)).weaken le_rfl (by omega)
  · exact (Cost.lit g (A:=Arg m) (H.wt,c) false).weaken (by decide) (by omega)

theorem Ready.change (a : Ready g h H t c) (d : Change m) :
    Cost g (patch H.toRoute t d) (H.wt,c) (H.applyChange t c d).wt (24*m) (tax m h) := by
  have hp (i : T) :
      Cost g (if H.root i = d.i then Code.mul (atIdx .fst i) (multiplier t d) else atIdx .fst i)
        (H.wt,c) ((H.applyChange t c d).wt i) 10 (tax m h) := by
    simp only [applyChange,move]
    split
    · exact ((a.left.get i).mul (a.mul d)).weaken le_rfl (by unfold tax; omega)
    · exact (a.left.get i).weaken (by decide) (ticket _ _).1
  exact (Cost.table hp).weaken (by simp [Line]; omega) le_rfl

end Flat
end Rank2.Local
