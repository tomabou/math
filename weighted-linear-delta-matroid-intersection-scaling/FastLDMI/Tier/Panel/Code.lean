import FastLDMI.Tier.Panel.Physical

/-! # Writing the live mask and terminal array, and resetting observations -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Panel
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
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

def remaining (a : Axis T) (U t : Finset T) :=
  mask a fun i => do
    let z ← bit t i
    test z (fun _ => ref false) (fun _ => bit U i)

def subtractPrice (a : Axis T) (p : T → ℤ) (t : Finset T) :=
  tab a fun i => do
    let z ← bit t i
    test z (fun _ => ref 0) (fun _ => read p i)

def install (a : Axis T) (u : Memory T I K) (z : Finset T × Install.Snapshot T I K) := do
  let t ← fst z
  let f ← snd z
  let U ← ref u.active
  let p ← ref u.price
  let m ← ref u.marks
  let V ← remaining a U t
  let p' ← subtractPrice a p t
  ref (Memory.mk V p' m f)

def reset (b : Axis I) (u : Memory T I K) := do
  let v ← ref u.active
  let p ← ref u.price
  let m ← ref u.marks
  let f ← ref u.snap
  let m' ← Flux.renew b m
  ref (Memory.mk v p m' f)

omit [Fintype T] in
theorem remaining_val (a : Axis T) (U t : Finset T) : (remaining a U t).val = U \ t := by
  ext i
  by_cases h : i ∈ t <;>
    simp [remaining,mask_val,Axis.mem_bits,test_val,bit,h]

omit [Fintype T] in
theorem remaining_time (a : Axis T) (U t : Finset T) :
    (remaining a U t).time ≤ 4+a.len*13 := by
  apply mask_le (n:=9)
  intro i; simp only [bind_time,bit,test_time,ref_time]
  split <;> decide

omit [Fintype T] in
theorem subtract_val (a : Axis T) (p : T → ℤ) (t : Finset T) :
    (subtractPrice a p t).val = remainder p t := by
  funext i
  simp [subtractPrice,tab_val,bit,test_val,Pulse.read,remainder]

omit [Fintype T] in
theorem subtract_time (a : Axis T) (p : T → ℤ) (t : Finset T) :
    (subtractPrice a p t).time ≤ 4+a.len*13 := by
  apply tab_le (n:=9)
  intro i; simp only [bind_time,bit,test_time,ref_time,Pulse.read]
  split <;> decide

theorem install_val (a : Axis T) (u : Memory T I K) (z : Finset T × Install.Snapshot T I K) :
    (install a u z).val = next u z.1 z.2 := by
  simp only [install,bind_val,Pulse.fst,Pulse.snd,ref_val,remaining_val,subtract_val,next]

theorem install_time (a : Axis T) (u : Memory T I K) (z : Finset T × Install.Snapshot T I K) :
    (install a u z).time ≤ 32*(a.len+1) := by
  have f := remaining_time a u.active z.1
  have g := subtract_time a u.price z.1
  simp only [install,bind_time,bind_val,Pulse.fst,Pulse.snd,ref_val,ref_time]
  omega

theorem reset_val (b : Axis I) (y : Face T I K) (f : Install.Snapshot T I K) :
    (reset b (display y f)).val = display y.reset f := rfl

theorem reset_time (b : Axis I) (u : Memory T I K) :
    (reset b u).time ≤ 16*(b.len+1) := by
  have f := Flux.renew_time b u.marks
  simp only [reset,bind_time,bind_val,ref_val,ref_time]
  omega


end
end FastLDMI.Tier.Panel
