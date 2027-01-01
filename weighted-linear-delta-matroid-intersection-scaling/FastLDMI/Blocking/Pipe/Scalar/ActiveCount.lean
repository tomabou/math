import FastLDMI.Blocking.Pipe.Scalar.BuyPrice

/-! Counting the unresolved columns requires one scan of the slab. Each such column gets an identical integer budget in the next round. -/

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

variable {α₀ α₁ : Sweep n}

variable {β₀ β₁ β₂ : Plan n}

def countStep (U : Finset (Fin n)) (i : Fin n) (k : ℕ) : Result ℕ :=
  if i ∈ U then ⟨k+1,fetch1+test1+arith1+produce 1⟩
  else ⟨k,fetch1+test1+produce 1⟩

def activeCount (U : Finset (Fin n)) : Result ℕ :=
  let y := lane n true
  let t := stride (countStep U) y.value 0
  ⟨t.value,callWith 2+y.cost+callWith 3+t.cost+produce 1⟩

theorem activeCount_eq (U : Finset (Fin n)) : (activeCount U).value = U.card := by
  have s (i : Fin n) (S : Finset (Fin n)) (k : ℕ) (l : ∀ j ∈ S, j < i)
      (d : k = (S ∩ U).card) :
      (countStep U i k).value = (insert i S ∩ U).card := by
    have z : i ∉ S := fun e => lt_irrefl _ (l _ e)
    by_cases y : i ∈ U
    · have a : insert i S ∩ U = insert i (S ∩ U) := by ext;simp;grind
      simp only [countStep,if_pos y,a,card_insert_of_notMem (show i ∉ S ∩ U by simp [z]),d]
    have a : insert i S ∩ U = S ∩ U := by ext;simp;grind
    simp only [countStep,if_neg y,a,d]
  have r := upward (step:=countStep U) (inv:=fun S k => k = (S ∩ U).card)
    s 0 (by simp)
  simpa only [activeCount,univ_inter] using r

theorem activeCount_time : (activeCount U).cost ≤ 48*(n+1) := by
  have s (i k) : (countStep U i k).cost ≤ 8 := by
    unfold countStep;split <;> simp only <;> scalar_charges
  have y := stride_time s (lane n true).value 0
  rw [lane_length] at y
  simp only [activeCount,lane_time]
  scalar_charges

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
