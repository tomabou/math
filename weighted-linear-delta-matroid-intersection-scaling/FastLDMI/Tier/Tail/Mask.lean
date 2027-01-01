import FastLDMI.Tier.Tail.Direct

/-! # Read the preimage and new support, then select candidate coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tail
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]



def pickMask (r : Axis I) (o v : Memory T I K) : Pulse (Finset I) := do
  let z ← ref o.snap
  let old ← ref z.saved
  let u ← ref old.saved
  let f ← ref v.snap
  let saved ← ref f.saved
  let l ← ref saved.saved
  let m ← ref o.marks
  Flux.spots r m u l

theorem pick_val (r : Axis I) (y : Face T I K) (f : Snapshot T I K) (v : Memory T I K) :
    (pickMask r (display y f) v).val = directMask y f v.snap := Flux.spots_val .. 

theorem pick_time (r : Axis I) (y : Face T I K) (f : Snapshot T I K) (v : Memory T I K) :
    (pickMask r (display y f) v).time + 1 + 6 ≤ 48*(r.len+1) := by
  have aux (r n : ℕ) (a : n ≤ 4+r*30) :
      (2+(2+(2+(2+(2+(2+(2+n)))))))+1+6 ≤ 48*(r+1) := by omega
  exact aux r.len _ (Flux.spots_time r y.marks f.saved.saved v.snap.saved.saved)

end
end FastLDMI.Tier.Tail
