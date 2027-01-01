import FastLDMI.Tier.Flux.Observe
import FastLDMI.Pulse.Sum

/-! # Metering candidate computation and each observation -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic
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

def fresh (m : Mark) (b : Bool) : Pulse Bool := do
  let s ← ref m.seen
  Pulse.cases s (fun _ => ref true) (fun c => Pulse.xor c b)

theorem fresh_val (m : Mark) (b : Bool) : (fresh m b).val = m.fresh b := by
  rcases m with ⟨_,_|c⟩
  · rfl
  cases c <;> cases b <;> rfl

theorem fresh_time (m : Mark) (b : Bool) : (fresh m b).time ≤ 8 := by
  rcases m with ⟨_,_|c⟩
  · exact Nat.le.intro (k:=2) rfl
  exact le_rfl

def spot (m : I → Mark) (o v : Finset I) (i : I) : Pulse Bool := do
  let a ← bit o i
  let b ← bit v i
  let d ← Pulse.xor a b
  test d (fun _ => do let g ← read m i; fresh g b) (fun _ => ref false)

def spots (r : Axis I) (m : I → Mark) (o v : Finset I) :=
  mask r (spot m o v)

def number (r : Axis I) (s : Finset I) :=
  countOn r s (fun _ => ref true)

def candidates (r : Axis I) (m : I → Mark) (o v : Finset I) := do
  let C ← spots r m o v
  let z ← number r C
  Pulse.join C z

omit [Fintype I] in
theorem spot_val (m : I → Mark) (o v : Finset I) (i : I) :
    (spot m o v i).val ↔ Bits.flag o i ≠ Bits.flag v i ∧ (m i).fresh (Bits.flag v i) := by
  simp [spot,test_val,bit,Pulse.xor,fresh_val,Pulse.read,Bits.flag]

omit [Fintype I] in
theorem spot_time (m : I → Mark) (o v : Finset I) (i : I) :
    (spot m o v i).time ≤ 26 := by
  simp only [spot,bind_time,bind_val,test_time,bit,Pulse.xor,Pulse.read,ref_time]
  split
  · have := fresh_time (m i) (decide (i ∈ v))
    omega
  decide

theorem spots_val (r : Axis I) (m : I → Mark) (o v : Finset I) :
    (spots r m o v).val = candidate m o v := by
  ext i
  simp [spots,mask_val,Axis.mem_bits,spot_val,candidate]

omit [Fintype I] in
theorem spots_time (r : Axis I) (m : I → Mark) (o v : Finset I) :
    (spots r m o v).time ≤ 4+r.len*30 :=
  mask_le r (n:=26) (spot_time m o v)

theorem candidates_val (r : Axis I) (m : I → Mark) (o v : Finset I) :
    (candidates r m o v).val = (candidate m o v,(candidate m o v).card) := by
  simp [candidates,number,spots_val,countOn_val,Pulse.join]

omit [Fintype I] in
theorem candidates_time (r : Axis I) (m : I → Mark) (o v : Finset I) :
    (candidates r m o v).time ≤ 64*(r.len+1) := by
  have y := spots_time r m o v
  have z := countOn_le r (spots r m o v).val (n:=1) (f:=fun _ => ref true) (fun _ => le_rfl)
  simp only [candidates,number,bind_time,Pulse.join]
  omega


end
end FastLDMI.Tier.Flux
