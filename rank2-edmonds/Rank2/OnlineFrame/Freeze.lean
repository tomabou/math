import Rank2.OnlineFrame.Labels

/-! Reindexing is allowed on the input of a batch. Flush even the
case with no pulses, to keep lookup chains bounded across batches. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

namespace Rank2.OnlineFrame
open Online Forest Forest.Frame Forest.Frame.Program
variable {I J T : Type} {A B : Wire} {c a b : ℕ}

open Numbered UniformForest UniformDense
variable [Numbered I]

def copy (L : Labels I J) : Run (NamesTable I J) :=
  fill (fun i => .step (L (code.symm i)) 48)

theorem copied (L : Labels I J) : readNames (copy L).val = L ∧
    (copy L).work ≤ fillW (size I) 48 := by
  have hh := fill_ok (f:=fun i => Run.step (L (code.symm i)) 48)
    (P:=fun i v => v=L (code.symm i)) (w:=48) (b:=0) fun _ => ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨?_,hh.work⟩
  funext i
  exact (hh.val (code i)).trans (congrArg L (code.symm_apply_apply i))

@[macro_inline] def freeze {q : Code A B} (e : EC q c b) (L : Labels I J) :
    FF' (Flow.send (V:=fun _ => B) L q) readNames c (b+(size I+1)) where
  run h x :=
    let t := e.run h x
    let v := copy L
    ⟨some ⟨v.val,t.val⟩,t.work+v.work+16,t.peak⟩

  ok := by
    intro K _ _ N h x y hx
    have he := e.ok h hx
    refine .send (z:=(copy L).val) rfl ?_ he.rep ?_
    · simp only [he.peak,(copied L).1]
      exact Trace.send (V:=fun _ => B) h y L q
    · have hw := he.paid
      have hs := (copied L).2
      change (e.run h x).work+(copy L).work+16 ≤ _
      unfold Credit at hw
      rw [← Nat.add_assoc (c*_), Nat.add_mul (c*_+b)]
      have hu : (copy L).work+16 ≤ (size I+1)*rate (N+(q.run h y).work) := by
        apply le_trans _ (Nat.mul_le_mul_left _ (rate_large _))
        unfold fillW at hs
        omega
      omega
  same := by
    intro K _ _ h g x
    simp only [Online.Same,(e.same h g x).1,(e.same h g x).2,and_self]
end Rank2.OnlineFrame
