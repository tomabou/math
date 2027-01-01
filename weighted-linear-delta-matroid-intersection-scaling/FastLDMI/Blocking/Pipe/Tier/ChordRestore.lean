import FastLDMI.Blocking.Pipe.Tier.ChordLabels

/-! # From a shared mask chart to a labeled solution -/

open Finset LDMI
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
open Micro Arms.Dag Spool Control
open MM (Result)
noncomputable section

set_option synthInstance.maxSize 2000
variable {I K D : Type} [LinearOrder I] [Field K] [DecidableEq K]
    {T S U V L H : Finset I} {A : I → I → K}
    {i j k : I} {x : I → K} {χ φ ψ : I → I}
    {o : Arms.Dag.Order I} {r : Room o}
    {g : Circuit I} {e : Gate I} {a b n m : ℕ} {l : List ℕ}

variable {t : ℕ → Option I} {p : ℕ → Bool} {u v : Option I} {c : List (I × I)}

open Numeric Numeric.Power
variable {δ : ℕ} {α β : Type} {R : Finset I} {xs : List I}

variable {w : Bins I} {P Q : Finset I} {p₀ : Plan I K} {q₀ : LayoutPlan I K}

open RestorePlan
variable [Fintype I]

variable {X : Type} [LinearOrder X] [Fintype X] {d₀ : Memo.Link X I K}
    {out : Ending D d₀} {b₀ : Lite.Chart D I K}


abbrev Choice (D I K : Type) := Option (Bid D I K × Finset I) × (I → I)

def reconstruct (r : Room o) (δ : ℕ) (A : I → I → K) (T : Finset I)
    (φ : I → I) (b : Lite.Chart D I K) : Result (Choice D I K) :=
  let p := resolve r T φ b
  let u := pick o δ A p.value.tips p.value.bins b
  ⟨(u.value,p.value.bins.color),callWith 4 + p.cost + fields 2 +
    callWith 6 + u.cost + fetch1 + produce 2⟩

theorem reconstruct_ok (r : Room o) (δ : ℕ) (d : Guide A S L)
    (p : Palette A S L φ) (v : VerifiedPeriod A S L φ out)
    (h : b₀.Encodes A S L φ out.colors out.winner) :
    let u := reconstruct r δ A (L \ S) φ b₀
    VerifiedPeriod A S L φ (update out u.value.2) ∧
    ExactResult A S L (update out u.value.2) u.value.1 ∧
    u.cost ≤ 720*r.term*b₀.size + 600*b₀.size + 3000*(o.axis.len+1) +
      Fintype.card I*(220*(δ+1)) := by
  obtain ⟨y,z,l,q⟩ := resolve_ok r d p v h
  obtain ⟨a,b⟩ := pick_ok (out:=update out (resolve r (L \ S) φ b₀).value.bins.color) o δ d y z h.safe l q rfl
  refine ⟨q,a,?_⟩
  have c := resolve_cost r (L \ S) φ b₀
  simp only [reconstruct]
  scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Chord
