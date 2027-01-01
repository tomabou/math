import FastLDMI.Arms.Coordinates.Inspect
import FastLDMI.Audit.Closures.Compact

/-! # Using both products of a single packing pass

The backing list is an input of the local program. The compact length,
coordinate array and scan data come from a single call to localize.
The existentially indexed output avoids a separate cardinality test. -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Reuse
open Arms Arms.Dag Arms.Coordinates
noncomputable section
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {xs : List V} {s u : Finset V} {P : List (Arms.Site V K)} {n k : ℕ}

abbrev Answer (V K : Type) := Σ n : ℕ, Coordinates.Report V K n

def survey (h : V → V) (B : Matrix V V K) (f : V → K) (xs : List V)
    (a : Answer V K) (k : ℕ) : Prop :=
  let q := Closures.localize h B f xs
  let m := q.result.1
  let p := q.result.2.1
  let G := q.result.2.2
  ∃ R y t, Scan.Compute (localAxis m) G R y t ∧
    let z := report p R y
    a = ⟨m,z.result⟩ ∧
    k = scanInit m + q.time + t + z.time +
      steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.write]

theorem inspect_exact {R : Coordinates.Report V K (order d s).length}
    (e : xs = order d s) :
    Inspect d h B s f R k ↔ survey h B f xs ⟨_,R⟩ k := by
  subst xs
  unfold survey
  rw [Closures.localize_exact]
  dsimp only
  rw [congrArg scanInit (length_order d s)]
  constructor
  · intro u
    cases u with
    | go u => exact ⟨_,_,_,u,rfl,rfl⟩
  · rintro ⟨R',y,t,c,e,rfl⟩
    have ee := eq_of_heq (Sigma.mk.inj e).2
    subst R
    exact .go c

end
end FastLDMI.Audit.Reuse
