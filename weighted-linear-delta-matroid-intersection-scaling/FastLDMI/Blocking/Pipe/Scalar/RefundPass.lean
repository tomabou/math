import FastLDMI.Blocking.Pipe.Scalar.Lane

/-! Greedy ascending discharge executes in linear cost and returns unused credit to its initial accounts. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

namespace Activation
variable {U F S D T R J H : Finset (Fin n)} {u v y z : Fin n}
  {p q f w b h e : CursorMap n} {links : Fin n → Option (Fin n)}

variable {r₀ r₁ : Refund n}

def refund (l : Links n) (h p f : CursorMap n) : Result (CursorMap n) :=
  let x := alloc n 0
  let init2 := alloc n 0
  let t := alloc n 0
  let r := Refund.mk x.value init2.value t.value
  let order := lane n true
  let y := stride (fun i v => transfer l h p f v i) order.value r
  ⟨y.value.left,3*callWith 2+x.cost+init2.cost+t.cost+produce 3+callWith 2+order.cost+
    callWith 3+y.cost+fetch1+produce 1⟩

theorem refund_ok (a : Balanced links h p f) (d : earlier links) :
    Funded links h p (refund links h p f).value := by
  let x := (alloc n 0).value
  let r := Refund.mk x x x
  have z : Open links h p f ∅ r := by constructor <;> simp
  have b := upward (inv:=Open links h p f)
    (step:=fun i v => transfer links h p f v i) (fun i _ _ t y => y.next d t) _ z
  exact b.finish a
 
theorem refund_time :
    (refund links h p f).cost ≤ 100*(n+1) := by
  let x := (alloc n 0).value
  have b := stride_time (step:=fun i v => transfer links h p f v i)
    (fun i v => transfer_time ..) (lane n true).value (Refund.mk x x x)
  unfold x at b
  simp only [lane_length,alloc_eq] at b
  simp only [refund,lane_time,alloc_eq]
  scalar_charges

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
