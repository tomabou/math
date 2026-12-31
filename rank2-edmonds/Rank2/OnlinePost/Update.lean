import Rank2.OnlinePost.Warp
import Rank2.OnlinePost.Entry

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

open Link

abbrev Case (e : Departure s) (j : Design m n p) :=
  s.spent + 2*e.size ≤ j.block ∧ s.delay+e.size ≤ j.block

@[macro_inline] def eligible (v : Trip e) (z : Blueprint f j c t) :
    Decidable (Case e j) := by
  unfold Case
  rw [← v.crew.origin.count,← v.crew.held,← v.acquired,← z.hblock]
  exact inferInstance

@[macro_inline] def permit (v : Trip e) (z : Blueprint f j c t) :
    EC (A:=A) (Meter.permit e j.block) N 1 := by
  rw [← z.hblock]
  exact Budget.permit v.crew.origin.spent v.crew.depth v.size z.block
    v.crew.origin.count v.crew.held v.acquired

def splitFee (m t : ℕ) :=
  1+Rows.fee t+2+(shapeFee m t+4096*(m+1))+1+64+1

@[macro_inline] def applyUpdates
    (v : Trip e) (u : Program X (actor c t) t) (z : Blueprint f j (actor c t) t)
    (x : Files r (actor c t) 32) (hn : stage c t ≤ N)
    (h : Proceed d e f j (stage c t) (slots t) N b) :
    GF (if hx : s.spent + 2*e.size ≤ j.block ∧ s.delay+e.size ≤ j.block then
          (Link.up f j r hx.2).retain.bind (W:=Scene.wire (m:=m) (p:=p) d n)
            fun q => if Function.Injective (entry e q) then
              Link.shape (r.pull .fst) X j hx.2 .snd else .fail
        else .fail)
      viewScene N (b+splitFee m t) := by
  refine GF.mono (GF.charge (.step () 64) (b:=64) ⟨le_rfl,rfl⟩
    (t:=1+Rows.fee t+2+(b+shapeFee m t+4096*(m+1))+1) ?_) le_rfl
    (by unfold splitFee;omega)
  refine @Arrange.choose _ _ _ _ _ _ _ _ (Case e j) (eligible v z)
    (fun hx => ?_) (fun hx => ?_)
  ·
    have hc : actor c t ≤ N := by unfold stage at hn;unfold actor;omega
    unfold Case at hx
    rw [dite_eq_left hx]
    refine GF.bind ((Entry.invoke (f:=f) (j:=j) (r:=r) (c:=actor c t) (t:=t) v z x
      hx.2 (by unfold actor;omega)).retain.mono hc le_rfl) ?_
    intro q
    let W := Both A (Both (Mat (First e q) (Fin p))
      (Mat (Line m) ↥(Cup.cols (entry e q))))
    exact Warp.invoke (A:=W) (q:=q) (d:=d) (n:=n) (m:=m) (p:=p) (f:=f) (j:=j) (X:=X)
      (e:=e) (r:=r.pull .fst) (y:=.snd) (c:=c) (t:=t) (a:=1+32+1) (N:=N) (b:=b)
      v u z hx.2 (x.pull EC.fst) (EC.snd.up (by decide)) (by decide) hn h
  ·
    unfold Case at hx
    rw [dite_eq_right hx]
    exact GF.fail.mono le_rfl (by omega)

/-- Linear reserve for preparing the concrete enumerations passed to
both extensions. The row axis uses two coordinates. The column axis
combines the resident columns with both sets of newly selected pivots.
The charge also covers the array directories on either axis, whether
or not a particular execution uses both choices. -/
def indexWork (m : ℕ) := 32768*(m+1)

theorem indexWork_covers (v : Resident s) (x : Movement s) (j : Design m n p)
    (q o : Thin.Choice (Fin p)) :
    512*(1 + 2*m + 2*x.road.size + p + Fintype.card s.J + q.1 + o.1) ≤ indexWork m := by
  have hx := x.fits.card.trans_le x.view.size_le
  have hs := v.second
  have hp := j.right
  have hq := Fintype.card_le_of_injective _ q.2.injective
  have ho := Fintype.card_le_of_injective _ o.2.injective
  simp only [Fintype.card_fin] at hq ho
  unfold width at hs hp
  unfold indexWork
  omega

private theorem fits :
    1+max (b+splitFee m t) (4096*(m+1)+7*32+t+80)+1+indexWork m+1 ≤ b+1048576*(m+t+1) := by
  unfold splitFee Rows.fee shapeFee Exterior.overhead slots scanFee Budget.cost
    UniformDense.fillW postFee indexWork
  omega

/-- Complete transition from a post-shift parcel. The only service
passed as a continuation is the implementation of the settled swing. -/
@[macro_inline] def update
    (v : Resident s) (x : Movement s) (u : Program X c t) (z : Blueprint f j c t)
    {r : Link A x.view d n} (old : Inspect.Files r.old c 32) (parcel : EC r.parcel c 32)
    (hi : s.delay ≤ j.block) (hn : 64*c+1024*t+1048576 ≤ N)
    (h : Proceed d x.view f j (64*c+1024*t+1048576) (16*t+1024) N b) :
    GF (r.update X j hi) viewScene N (b+1048576*(m+t+1)) := by
  let y := prepare v x
  let w : Files r c 32 := ⟨old,parcel⟩
  have hc : c ≤ actor c t := by unfold actor;omega
  unfold Link.update
  exact GF.mono (GF.charge (.step () (indexWork m)) (b:=indexWork m) ⟨le_rfl,rfl⟩
    (GF.branch (permit y z)
    (fun _ => applyUpdates y (u.mono hc le_rfl) (scaleBlueprint z hc) (w.mono hc le_rfl) hn h)
    (fun _ => overflow w y u z hi (by omega)))) le_rfl fits

end Rank2.OnlinePost
