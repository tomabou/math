import FastLDMI.CounterAudit.Short
import FastLDMI.CounterAudit.Children

/-! Survey recursion with stored component headers and a branch on at most three tags. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

open Audit.Sites

variable [DecidableEq V] [Field K] [DecidableEq K]
  {h : V → V} {B : Matrix V V K} {k m : ℕ} {l : List V} {L : List (Label V K)}

mutual
inductive Survey (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → List (Label V K) → ℕ → Prop
  | empty : Survey h B k [] [] emptyFee
  | init {v l P m} {t : Measured (Tree V)} :
      t = prepare B (v :: l) v k (v :: l) →
      Visit h B k (v :: l) (partners h (v :: l)).result v (v :: l) t.result P m →
      Survey h B k (v :: l) P (startFee+(partners h (v :: l)).time+t.time+m)

inductive Visit (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → (V → V) → V → List V → Tree V → List (Label V K) → ℕ → Prop
  | leaf {xs mate v l T p b} : short K v l = ⟨some p,b⟩ →
      Visit h B k xs mate v l T [p] b
  | split {xs mate v l T} {c : Measured (Halves V K)} {P u L R j b m a} :
      short K v l = ⟨none,a⟩ → c = divideAt B mate xs k v l T →
      PourRows h B c.result.left.data c.result.column P u j →
      Survey h B k u L b →
      Visit h B k xs mate v c.result.right.data c.result.root R m →
      Visit h B k xs mate v l T (splice P L R).result
        (a+28+c.time+j+b+m+(splice P L R).time)
end

theorem pad (z : FreshRows h B k l L m) : Survey h B k l L m := by
  induction z using FreshRows.rec (motive_2 := fun xs mate v l T P m _ =>
      Visit h B k xs mate v l (encode T) P m) with
  | empty => exact .empty
  | @init v l P m _ ih =>
    exact .init (t:=observe encode (Seg.prepare B (v :: l) v k (v :: l)))
      (prepare_ok _ _ _ _ _).symm ih
  | @leaf xs mate v l T b => exact .leaf (short_small K v l b)
  | @split xs mate v l T c P u L R j b m a w r _ _ g p =>
    exact .split (c:=observe halves c) (a:=10) (short_large K v l a)
      (by rw [divideAt_ok,w]) r g p

end Sizes
end
end FastLDMI.CounterAudit
