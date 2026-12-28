import GMP.Epoch.Probe
import GMP.Epoch.Wake

/-! # A query changes the credit of only one diagram -/

namespace GMP.Epoch

open GMP.Queries.Digit GMP.Cost GMP.Near.Engine
open GMP.Near.Bins (Snapshot Changes)
open GMP.Near.Pure (Values)
open GMP.Near.Short (Menu)
open GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

variable {E : Type} {c d k j : ℕ} {f b : Bool}
variable {a : Duo E} {S R : Snapshot E} {v : Values} {e : E}
  {x y : Batch 4} {U V : Menu × Menu}
  {z : a.Active} {w : a.Ready}
variable {o : Stock a x y} {t : Prompt 4} {P Q : ℕ → Prop}

namespace Stock

attribute [local irreducible] probe

private theorem sum_left {x y u v i j : ℕ} (p : x+y ≤ u+i) :
    x+(y+v) ≤ u+v+(i+j) := by omega

private theorem sum_right {x y u v i j : ℕ} (p : x+y ≤ v+j) :
    x+(u+y) ≤ u+v+(i+j) := by omega

theorem Hot.look (h : o.Hot S U v z) (good : a.Offered x y S U v z.2 f t P Q) :
    let res := a.look f (z,t)
    res.1.1.2 = z.2 ∧ o.Hot S U v res.1.1 ∧ Near.Union.Result Q res.1.2 ∧
      res.2+o.credit v res.1.1 ≤ o.credit v z+search a x y := by
  cases f
  · change Supports a.r y S U.2 v z.2 t P Q at good
    obtain ⟨eq,next,reply,paid⟩ := o.ok.2.probe_spec h.2 good.1
    simp only [Duo.look,ite_false,Bool.false_eq_true,Duo.right,frame,Runner.find]
    rw [eq]
    exact ⟨rfl,⟨h.1,next⟩,result good.2 reply,sum_right paid⟩
  change Supports a.l x S U.1 v z.2 t P Q at good
  obtain ⟨eq,next,reply,paid⟩ := o.ok.1.probe_spec h.1 good.1
  simp only [Duo.look,ite_true,Duo.left,frame,Runner.find]
  rw [eq]
  exact ⟨rfl,⟨next,h.2⟩,result good.2 reply,sum_left paid⟩

end Stock

end GMP.Epoch
