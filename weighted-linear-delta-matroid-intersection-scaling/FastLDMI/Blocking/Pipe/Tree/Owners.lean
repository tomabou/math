import FastLDMI.Blocking.Pipe.Tree.Separation

/-! Proof interpretation of the owner and the candidate vectors. Runtime selection uses the stored addresses. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {f f₁ f₂ : Forecast N K} {y y₁ y₂ : Stack N K} {t₀ : Trial N K}
  {quota acc : ℕ} {items : List (Record N K)}

variable {s s' : Sheet N} {e e' : Record N K} {w : ℕ} {r₁ : Authority N K}

def assign {D₀ : Type} (ll : List (Group N K)) (f : Group N K → Fin N → D₀)
    (d : Fin N → D₀) (u : Fin N) : D₀ := by
  classical
  exact if e : ∃ X ∈ ll, u ∈ X.band.full then f e.choose u else d u

def tint (ll : List (Group N K)) : Color N K := assign ll Group.vector (fun _ => 0)

def casesOf (ll : List (Group N K)) : Choices N := assign ll Group.chosen (fun _ => ∅)

def owner (ll : List (Group N K)) : Fin N → Bundle N K :=
  assign ll (fun X _ => X.band) (fun i => ⟨⟨∅,i,0⟩,∅,i⟩)

theorem Placed.assign_eq {D₀ : Type} (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (h : u ∈ X.band.full)
    (f : Group N K → Fin N → D₀) (d : Fin N → D₀) : assign ll f d u = f X u := by
  have e : ∃ Y ∈ ll, u ∈ Y.band.full := ⟨X,m,h⟩
  rw [assign,dif_pos e,a.same r e.choose_spec.1 m e.choose_spec.2 h]

theorem Placed.owner_eq (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (h : u ∈ X.band.full) : owner ll u = X.band :=
  a.assign_eq r m h _ _

theorem Placed.tint_eq (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (h : u ∈ X.band.full) : tint ll u = X.vector u :=
  a.assign_eq r m h _ _

theorem Placed.cases_eq (a : Placed p b ll) (r : b ≤ N)
    (m : X ∈ ll) (h : u ∈ X.band.full) : casesOf ll u = X.chosen u :=
  a.assign_eq r m h _ _

end
end FastLDMI.Blocking.Tree
