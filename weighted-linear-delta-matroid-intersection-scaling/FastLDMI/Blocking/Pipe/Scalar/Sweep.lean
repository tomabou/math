import FastLDMI.Blocking.Pipe.Scalar.BidCorrect

/-! A descending sweep updates the cursor, message and receipt arrays at one vertex. A residual transfer increments only the chosen earlier account. -/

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

variable [LinearOrder I] [Fintype I] {A : Readout n I K} {a₀ a₁ : Find n}

variable {choice other : Option (Fin n)} {offer : Bid n}

theorem claim_price :
    (claim u m c choice a₀).value.pos = a₀.pos ∧
      (claim u m c choice a₀).cost ≤ 28 := by
  unfold claim
  split <;> exact ⟨rfl,by simp only;scalar_charges⟩

theorem bid_price (g : A.shallow r) :
    (bid A F U u m k c choice).cost + unitPrice r*(bid A F U u m k c choice).value.pos ≤
      90 + unitPrice r + unitPrice r*k := by
  have v := seek_time (F:=F) (u:=u) (m:=m) (k:=k) (c:=c) g
  have w := claim_price (u:=u) (m:=m) (c:=c) (choice:=choice)
    (a₀:=(seek A F u m k c).value)
  unfold bid
  split
  · simp only [w.1];scalar_charges
  · simp only;scalar_charges

structure Sweep (n : ℕ) where
  pos : CursorMap n
  cash : CursorMap n
  links : Links n
  out : CursorMap n
  spent : CursorMap n
  pick : Option (Fin n)

def deposit (cash : CursorMap n) (a : Bid n) : Result (CursorMap n) :=
  match a.dest with
  | none => ⟨cash,fetch1+test1+produce 1⟩
  | some i => ⟨Function.update cash i (cash i+a.out),2*fetch1+test1+fetch1+arith1+store1+produce 1⟩

def Sweep.record (s : Sweep n) (i : Fin n) (a : Bid n) : Sweep n :=
  ⟨Function.update s.pos i a.pos,(deposit s.cash a).value,
    Function.update s.links i a.dest,Function.update s.out i a.out,
    Function.update s.spent i a.spent,a.pick⟩

def down (A : Readout n I K) (F U : Finset (Fin n)) (m : ℕ)
    (i : Fin n) (s : Sweep n) : Result (Sweep n) :=
  let a := bid A F U i m (s.pos i) (s.cash i) s.pick
  ⟨s.record i a.value,fields 6+2*fetch1+callWith 8+a.cost+fields 5+
    callWith 2+(deposit s.cash a.value).cost+4*store1+produce 6⟩

theorem paid_in (i : Fin n) :
    (deposit h offer).value i = h i + if offer.dest = some i then offer.out else 0 := by
  unfold deposit
  cases j : offer.dest with
  | none => simp
  | some y =>
    by_cases t : i = y
    · subst y;simp
    simp [t,Ne.symm t]

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
