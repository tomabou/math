import Rank2.OnlineMeter.Levels

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineMeter
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest UniformForest.Queue
open UniformDense (Post)
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s t p r v : ℕ} {Y : Memory m p} {S : Lane m p} {e : Departure S} {D : Swing e}


def allowance (m : ℕ) := 100000000*(m+1)*(limit (m+1))^2

@[macro_inline] def potential (l : Layout Y) : Run ℕ :=
  let a := active l.physical
  let t := trees l.physical
  let c := candidates l.physical
  let v := locked l.physical
  let z := remaining l.physical l.grouped
  .step (4*(m-a.val)+2*t.val+c.val+(m-v.val)+z.val)
    (a.work+t.work+c.work+v.work+z.work+64)

theorem potential_ok (l : Layout Y) :
    Post (potential l) (2000*(m+1)*limit (m+1)) 0 (· = Y.potential) := by
  refine ⟨?_,?_,le_rfl⟩
  · simp only [potential,Run.step,(active_ok l).val,(trees_ok l).val,
      (candidates_ok l).val,(locked_ok l).val,(remaining_ok l).val]
    rfl
  have ha := (active_ok l).work
  have ht := (trees_ok l).work
  have hc := (candidates_ok l).work
  have hv := (locked_ok l).work
  have hz := (remaining_ok l).work
  dsimp only [potential,Run.step]
  unfold limit at hz ⊢
  ring_nf at hz ⊢
  omega

@[macro_inline] def estimate (v : Layout S.Y) (u : Layout D.Z)
    (g : Flags S.Y e.flight.changes) (spent size b : ℕ) : Run (Option ℕ) :=
  let prev := potential v
  let next := potential u
  let diff := changed v.physical g.contains
  let t := spent+(2*size+3*diff.val+13*(prev.val-next.val))
  .step (if t ≤ b then some t else none) (prev.work+next.work+diff.work+64)

theorem estimate_ok (v : Layout S.Y) (u : Layout D.Z)
    (g : Flags S.Y e.flight.changes) (spent size b : ℕ)
    (hs : spent = S.spent) (he : size = e.size) :
    Post (estimate v u g spent size b) (allowance m) 0
      (· = if D.spent ≤ b then some D.spent else none) := by
  refine ⟨?_,?_,le_rfl⟩
  · simp only [estimate,Run.step,(potential_ok v).val,(potential_ok u).val,
      (changed_ok v _ g).val,hs,he]
    rfl
  have ha := (potential_ok v).work
  have hb := (potential_ok u).work
  have hc := (changed_ok v _ g).work
  dsimp only [estimate,Run.step,allowance]
  unfold limit at ha hb ⊢
  ring_nf at ha hb ⊢
  omega

end Rank2.OnlineMeter

