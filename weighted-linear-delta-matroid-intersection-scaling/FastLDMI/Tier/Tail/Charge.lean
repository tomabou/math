import FastLDMI.Tier.Tail.Mask

/-! # Prepare the masked charge and sequence the branch code -/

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



variable {π : Pricer T I K} {loc : Site T I K} {κ s R₁ : ℕ}
  {x₀ x₁ : Progress T I K}
def charge (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (o v : Memory T I K) : Pulse (Memory T I K) := do
  let C ← pickMask cfg.right o v
  let snap ← ref o.snap
  let saved ← ref snap.saved
  let old ← ref saved.saved
  update cfg π α 0 old C v

def take (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (u : Memory T I K) : Pulse (Memory T I K) := do
  let v ← openAt cfg α true 0 u
  charge cfg π α u v

def consume (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (u : Memory T I K) : Pulse (Memory T I K) := do
  let b ← cfg.ask u
  test b (fun _ => take cfg π α u) (fun _ => ref u)

theorem charge_val (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (v : Memory T I K) :
    (charge cfg π α (display y f) v).val =
      (update cfg π α 0 f.saved.saved (directMask y f v.snap) v).val := by
  simp only [charge,bind_val,pick_val,ref_val]
  rfl

theorem charge_time (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (y : Face T I K) (f : Snapshot T I K) (v : Memory T I K) :
    (charge cfg π α (display y f) v).time ≤
      48*(cfg.right.len+1) + (update cfg π α 0 f.saved.saved (directMask y f v.snap) v).time := by
  have k {n b c : ℕ} (a : n+1+6 ≤ b) : n+1+(2+(2+(2+c))) ≤ b+c := by omega
  simp only [charge,bind_time,pick_val,ref_val,ref_time]
  exact k (pick_time cfg.right y f v)

end
end FastLDMI.Tier.Tail
