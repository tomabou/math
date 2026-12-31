import Rank2.UniformForest.InteriorAnswer

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Forest.Screening UniformDense

variable {Q : Y.nodes → Code A Flag} {l : List (Queue.Ref Y)} {u : Bool}
    {z : Vector Bool m}

@[macro_inline] def more (o : Queue.Ref Y) (e : Bool)
    (x : FF' (walk u Q (l.map Queue.Ref.idx)) Answer.view c 2) :
    FF' ((walk u Q (l.map Queue.Ref.idx)).bind fun a => Flow.label (a.push o.idx e))
      Answer.view c 5 :=
  x.bind (next:=Answer.view) (q:=fun r => Flow.label (A:=A) (r.push o.idx e)) (fun a =>
    Answer.emit (r:=a.view.push o.idx e) (a.add o e) (Guard.spec_wrap (a.view.push o.idx e)))

@[macro_inline] def inspect (mode : Bool) (hm : mode=u)
    (q : ∀ i : Queue.Ref Y, EC (Q i.idx) c b)
    (z : Vector Bool m) (hz : ∀ i, z.get i=false)
    (hc : b+6 ≤ c) (l : List (Queue.Ref Y)) :
    FF' (walk u Q (l.map Queue.Ref.idx)) Answer.view c 2 := by
  refine descendList (P:=fun l => FF' (walk u Q (l.map Queue.Ref.idx))
    Answer.view c 2) (fun _ => ?_) (fun o l ih => ?_) l
  · rw [List.map_nil,walk]
    exact Answer.emit (Answer.initial Y z hz) (Guard.spec_wrap _)
  rw [List.map_cons,walk]
  refine (FF'.branch (q o) (b:=5) (fun _ => ?_) (fun _ => more o false (ih ()))
    (by omega)).pad
  exact FF'.byBit mode (by rw [hm]) (fun _ =>
    (Answer.emit (Answer.only o z hz) (Guard.spec_wrap _)).pad)
    (fun _ => more o true (ih ()))

@[macro_inline] def scan (mode : Bool) (hm : mode=u)
    (q : ∀ i : Queue.Ref Y, EC (Q i.idx) c b)
    (hc : b+6 ≤ c) (l : List (Queue.Ref Y)) :
    FF' (walk u Q (l.map Queue.Ref.idx)) Answer.view c (2+fillW m 32+1) := by
  let z := fill (n:=m) fun _ => Run.step false 32
  have hs := fill_ok (n:=m) (f:=fun _ => Run.step false 32)
    (w:=32) (b:=0) (P:=fun _ v => v=false) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  exact FF'.charge z ⟨hs.work,Nat.eq_zero_of_le_zero hs.peak⟩
    (inspect mode hm q z.val hs.val hc l)
end Rank2.UniformForest.Interior
