import FastLDMI.Blocking.Pipe.Series.Bits

/-! Each test names two already gathered columns and carries an opaque identifier. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

structure Ticket (D : Type) (N : ℕ) where
  tag : D
  left : Fin N
  right : Fin N

abbrev Request (D : Type) (N : ℕ) (K : Type) := Bid (Ticket D N) (Fin N) K

namespace Ticket

def bid (A : Table N K) (x : Ticket D N) : Request D N K :=
  ⟨x,A x.left,A x.right⟩

def admit (A : Table N K) (x : Ticket D N) :=
  Result.mk (bid A x) (fields 2+2*fetch1+produce 3)

def offer (A : Table N K) (xs : List (Ticket D N)) :=
  walk (admit A) xs

def covered (xs : List (Ticket D N)) (ids : List (Fin N)) :=
  ∀ r ∈ xs, r.left ∈ ids ∧ r.right ∈ ids

theorem offer_value (A B : Table N K) (xs : List (Ticket D N)) (ids : List (Fin N))
    (a : covered xs ids) (e : ∀ i ∈ ids, B i = A i) :
    (offer B xs).value = xs.map (bid A) := by
  rw [offer,walk_value]
  apply List.map_congr_left
  intro r b
  simp only [admit,bid,e _ (a r b).1,e _ (a r b).2]

theorem offer_time (A : Table N K) (xs : List (Ticket D N)) :
    (offer A xs).cost ≤ xs.length*36+5 := by
  exact walk_cost (n:=11) _ _ (fun i _ => by simp only [admit];scalar_charges)

end Ticket

abbrev Index (d : Curve.Sizes) := Fin d.capacity
abbrev SetOf (d : Curve.Sizes) := Finset (Index d)
abbrev Pages (d : Curve.Sizes) := Mosaic.Screen.Pages d.side d.levels
abbrev Local (d : Curve.Sizes) (K : Type) := Wall.Data d.levels d.capacity K

structure BandInput (d : Curve.Sizes) (V W D K : Type) where
  table : Buffer V W K
  lens : Aperture d.capacity V W
  claims : List (Ticket D d.capacity)
  ids : List (Index d)
  avail : SetOf d
  sources : SetOf d
  prior : SetOf d
  palette : Index d → Index d
  cache : Local d K
  pages : Pages d

end
end FastLDMI.Blocking.Tree
