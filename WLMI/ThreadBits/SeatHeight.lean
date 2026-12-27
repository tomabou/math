import WLMI.ThreadBits.PickLens
import WLMI.ThreadBits.SpineFinish
import WLMI.Blocking.FarPublish

/-! # Operand sizes for the selected basis and its complementary panel -/
noncomputable section
namespace WLMI.ThreadBits.Seats
open WLMI.History WLMI.Model WLMI.Gauss WLMI.Copanel WLMI.Skin WLMI.Height WLMI.Layer
open WLMI.Twin (tree Value draw)
open WLMI.PivotBits.TraceCheck (plain cat fork)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r t u v b j a l p s d : ℕ} {A : Skin.Pack K n r} {x : Copanel.Task K n r}
    {z : Copanel.Seat K n r} {Q : Copanel.Select K n r u} {T : Skin.Kit K n r t}
    {B : MM.Product K n n r v} {F : MM.Family s s s (s+s+d)}
set_option maxRecDepth 4096
set_option maxHeartbeats 240000

structure Classified (C : Machine K) (x : Copanel.Task K n r) (l b : ℕ) : Prop where
  pack : PackOK C.g l b x.1
  basis : Table C.g x.2.2.1 b

theorem task (h : Wide.Returning C F T) (ha : PackOK C.g l b A) (w : Wt (n+n)) :
    Classified C (Copanel.task T A w) l b := by
  refine ⟨ha,?_⟩
  change Table C.g (T.lens.find A.2.1 (Copanel.onRed w)).1 b
  obtain ⟨f,hf⟩ := h.selects A.2.1 (Copanel.onRed w)
  rw [← hf]
  exact (Wide.sides ha).2.identity.select f

def basisCost (C : Machine K) (r b : ℕ) := r*(b+C.g.loss+r)+b+C.g.loss+r
def frontCost (C : Machine K) (r b : ℕ) := b+b+C.g.loss+r
def sideCost (C : Machine K) (n r l b : ℕ) :=
  let e := frontCost C r b
  e+(basisCost C r b+l+C.g.loss+e+C.g.loss+n+1)+C.g.loss

theorem Classified.Y (h : Classified C x l b) :
    Table C.g (Copanel.D x.1 x.2.2.1) (basisCost C r b) := by
  simpa only [Copanel.D,basisCost,Fintype.card_fin] using
    h.basis.inverseAll.times (Wide.sides h.pack).2

theorem Classified.front (h : Classified C x l b) :
    Table C.g (Copanel.J x.1 x.2.2.1) (frontCost C r b) := by
  simpa only [Copanel.J,frontCost,Fintype.card_fin] using
    (Wide.sides h.pack).1.times h.basis

theorem minusOne {X : Sq K r} (h : Table C.g X b) : Table C.g (X-1) (b+1) := by
  obtain ⟨q,hq,hd,he⟩ := h
  refine ⟨q,hq,C.g.mono (Nat.le_succ _) hd,?_⟩
  intro i j
  rw [Matrix.sub_apply,mul_sub,sub_eq_add_neg]
  apply C.g.plus (he i j)
  apply C.g.neg
  rw [Matrix.one_apply]
  split
  · rw [mul_one]; exact hd
  · rw [mul_zero]; exact C.g.zero _

theorem Classified.side (h : Classified C x l b) : Table C.g (Copanel.side x) (sideCost C n r l b) := by
  have hp := minusOne ((h.Y.scale h.pack.2).times h.front)
  rw [Fintype.card_fin] at hp
  exact Woodbury.side h.front.transpose hp.transpose

structure Small (C : Machine K) (z : Copanel.Seat K n r) (a b : ℕ) : Prop where
  y : Table C.g z.Y a
  norm : Table C.g z.N b

theorem Classified.seat (h : Classified C x l b) (Q : Copanel.Select K n r u) :
    Small C (Copanel.seat Q x) (basisCost C r b) (basisCost C r (sideCost C n r l b)) := by
  refine ⟨h.Y,?_⟩
  have hn := (h.side.select (Copanel.pick Q x)).inverseAll.times h.side
  rw [Fintype.card_fin] at hn
  exact hn

end WLMI.ThreadBits.Seats
end
