import FastLDMI.Blocking.Pipe.Scalar.ActiveCount

/-! The uniform opening stake is eight slab widths per allowed batch slot. The account array is initialized by one charged membership test per vertex. -/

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

def stake (B n : ℕ) := 8*B*n

def bank (U : Finset (Fin n)) (p : CursorMap n) (B : ℕ) : Plan n :=
  ⟨∅,p,fun i => if i ∈ U then stake B n else 0⟩

def openBank (U : Finset (Fin n)) (p : CursorMap n) (B : ℕ) : Result (Plan n) :=
  let h := tabulate (Bound.given n)
    (fun i => Result.mk (if i ∈ U then stake B n else 0) (fetch1+test1+pass1))
  let t := emptyBits n
  ⟨⟨t.value,p,h.value⟩,2*arith1+callWith 2+h.cost+callWith 1+t.cost+produce 3⟩

theorem openBank_eq (U : Finset (Fin n)) (p : CursorMap n) (B : ℕ) :
    openBank U p B = ⟨bank U p B,23+n*10⟩ := by
  unfold openBank
  rw [MM.tabulate_uniform (Bound.given n) (fun i => if i ∈ U then stake B n else 0),
    emptyBits_eq]
  simp only [bank,Result.mk.injEq,MM.loopCost,true_and]
  scalar_charges

theorem bank_valid (a : Below p) : Tentative A F U p (stake G n) (bank U p G) := by
  constructor
  · exact empty_subset _
  · exact fun _ => le_rfl
  · exact a
  · simp [bank]
  · exact fun _ _ _ h => h
  intro i
  simp only [bank]
  split <;> omega

theorem bank_volume (t : S ⊆ U) :
    volume S (bank U p G).h = stake G n*S.card := by
  have z : S.filter (fun i => i ∈ U) = S := filter_true_of_mem (fun _ j => t j)
  exact (set_cost S (fun i => i ∈ U) (stake G n)).trans (by rw [z])

theorem bank_total : volume univ (bank U p G).h = stake G n*U.card := by
  have z : univ.filter (fun i => i ∈ U) = U := by ext;simp
  exact (set_cost _ (fun i => i ∈ U) (stake G n)).trans (by rw [z])

end Activation

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
