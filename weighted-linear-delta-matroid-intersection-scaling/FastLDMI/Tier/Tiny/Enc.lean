import FastLDMI.Tier.Tiny.Quote
import FastLDMI.Tier.Tiny.Change

/-! # Building the mask and price arrays from the marked state -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tiny
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel Tail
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


variable {alg : Edit (Axes T I) K} {loc : Site T I K} {κ s R₁ : ℕ}
    {L₁ : Polar.Change (Axes T I) K}


def labels (r : Axis (Axes T I)) (C : Finset I) :=
  Pulse.mask r fun i =>
    Pulse.view i (fun _ => ref false) fun j =>
      Pulse.view j (bit C) (bit C)

theorem labels_val (r : Axis (Axes T I)) (C : Finset I) :
    (labels r C).val = axes ∅ C := by
  ext i
  rcases i with _|(_|_) <;> simp [labels,mask_val,Axis.mem_bits,view,bit]

theorem labels_time (r : Axis (Axes T I)) (C : Finset I) :
    (labels r C).time ≤ 4+r.len*13 := by
  apply mask_le r (n:=9)
  rintro (_|(_|_)) <;> simp [view,bit]

def signed (w : I → ℤ) (d : Finset I) (i : I) := do
  let x ← Pulse.read w i
  let b ← bit d i
  test b (fun _ => intNeg x) (fun _ => ref x)

theorem signed_val (w : I → ℤ) (d : Finset I) (i : I) :
    (signed w d i).val = LDMI.change d w i := by
  simp [signed,LDMI.change,Pulse.read,bit,test_val,intNeg]

theorem signed_time (w : I → ℤ) (d : Finset I) (i : I) :
    (signed w d i).time ≤ 12 := by
  simp only [signed,bind_time,Pulse.read,bit,test_time,intNeg,ref_time]
  split <;> decide

def charges (r : Axis (Axes T I)) (w : I → ℤ) (d : Finset I) :=
  Pulse.tab r fun i =>
    Pulse.view i (fun _ => ref 0) fun j =>
      Pulse.view j (signed w d) (signed w d)

theorem charges_val (r : Axis (Axes T I)) (w : I → ℤ) (d : Finset I) :
    (charges r w d).val = Trail.fee T w d := by
  funext i
  rcases i with _|(_|_) <;> simp [charges,Trail.fee,tab_val,view,signed_val]

theorem charges_time (r : Axis (Axes T I)) (w : I → ℤ) (d : Finset I) :
    (charges r w d).time ≤ 4+r.len*22 := by
  apply tab_le r (n:=18)
  rintro (_|i|i)
  · exact le_rfl.trans (by change 4 ≤ 18; decide)
  all_goals
    simp only [view,Sum.elim_inl,Sum.elim_inr]
    have := signed_time w d i
    omega

def raiseAt (r : Axis (Axes T I)) (P : Axes T I → ℤ) (D : Finset (Axes T I)) :=
  tab r fun i => do
    let v ← Pulse.read P i
    let b ← bit D i
    test b (fun _ => intAdd v 4) (fun _ => ref v)

theorem raiseAt_val (r : Axis (Axes T I)) (P : Book (Axes T I) K) (C : Finset I) :
    (raiseAt r P.pay (axes ∅ C)).val = (newer P C).pay := by
  ext i
  simp [raiseAt,tab_val,test_val,Pulse.read,bit,intAdd,newer]
  split <;> simp

theorem raiseAt_time (r : Axis (Axes T I)) (p : Axes T I → ℤ) (D : Finset (Axes T I)) :
    (raiseAt r p D).time ≤ 4+r.len*17 := by
  apply tab_le r (n:=13)
  intro i
  simp only [raiseAt,bind_time,Pulse.read,bit,test_time,intAdd,ref_time]
  split <;> decide

end
end FastLDMI.Tier.Tiny
