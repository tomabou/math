import FastLDMI.Audit.Sites.Panel
import FastLDMI.Audit.Sites.Coat
import FastLDMI.Arms.TJ.Gather.Answer

/-!
The many-source evaluation and recovery closures capture the entry list
produced by `stage`. In particular even a subsequent evaluation on a
different vector uses that same list and the same row pointer.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section
variable {A : Type} {l : List V}

def queryRows (U : List (TF.Entry V K)) (W : List (Dag.Label (Lane.Idx A (Fin n)) K))
    (r : V → K) : Measured (List K) :=
  let x := fillRows n U r
  let y := evaluate (Lane.wide A x.result) W
  ⟨y.result,x.time+y.time+Dag.Work W*steps [.read,.jump,.read]+
    steps [.read,.read,.jump,.read,.read,.jump,.write,.write]⟩

omit [DecidableEq V] in
theorem query_exact (N : List (Loom.Block V K)) (W : List (Dag.Label (Lane.Idx A (Fin n)) K)) :
    queryRows (Loom.flat N) W = Gather.query N W := by
  funext r
  unfold queryRows Gather.query
  rw [fill_exact]

variable [Fintype A] [LinearOrder A] [DecidableEq K]

inductive FetchRows (axis : Axis A) (o : Order (Lane.Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (W : List (Dag.Label (Lane.Idx A (Fin n)) K)) (U : List (TF.Entry V K)) :
    ℕ → List V × V → ℕ → Prop
  | run {e : Fin W.length} {S x a i t y} :
    Recover o (TJ.Queue.feed π J H) (W.get e) S x →
    (Gather.locate axis S).result.1 = some a →
    (W.get e).1.2 = Lane.pos i →
    TF.Collect (insert i (Gather.locate axis S).result.2) 0 U t y →
    FetchRows axis o π J H W U e.val (t,π a) (Gather.access axis S W+x+y)

omit [DecidableEq V] in
theorem fetch_exact (axis : Axis A) (o : Order (Lane.Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (N : List (Loom.Block V K)) (W : List (Dag.Label (Lane.Idx A (Fin n)) K)) :
    FetchRows axis o π J H W (Loom.flat N) = Gather.Fetch axis o π J H W N := by
  funext i v t
  apply propext
  constructor
  · intro z
    cases z with
    | run a b c e => exact .run a b c e
  intro z
  cases z with
  | run a b c e => exact .run a b c e

def answerRows (l : List V) (s D : Finset V) (m : V → V)
    (axis : Axis A) (o : Order (Lane.Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (U : List (TF.Entry V K)) (W : List (Dag.Label (Lane.Idx A (Fin n)) K))
    (mask : ℕ → Bool) : Many.Extended.Reply V K :=
  ⟨⟨W.length,coverRows l (erased D m s) (Coat.skip mask) (queryRows U W),
    FetchRows axis o π J H W U⟩,mask⟩

theorem answer_exact (a : l = order d s) (D : Finset V) (m : V → V)
    (axis : Axis A) (o : Order (Lane.Idx A (Fin n))) (π : A → V)
    (J : V → Board (Fin n) K) (H : Fin n → Fin n → K)
    (N : List (Loom.Block V K)) (W : List (Dag.Label (Lane.Idx A (Fin n)) K))
    (mask : ℕ → Bool) :
    answerRows l s D m axis o π J H (Loom.flat N) W mask =
      Gather.answer d s D m axis o π J H N W mask := by
  unfold answerRows Gather.answer
  rw [query_exact N,fetch_exact _ _ _ _ _ N,cover_exact a]

end

end FastLDMI.Audit.Sites
