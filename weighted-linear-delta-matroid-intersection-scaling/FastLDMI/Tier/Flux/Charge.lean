import FastLDMI.Tier.Flux.Watch

/-! # Explicit marking, observation resets, and creation of the weight array -/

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

def adjust (m : Mark) (cur : Bool) := do
  let f ← fresh m cur
  test f (fun _ => do
    let z ← ref m.z
    let k ← test cur (fun _ => intAdd z 1) (fun _ => intSub z 1)
    let s ← ref (some cur)
    ref (Mark.mk k s)) (fun _ => ref m)

def revise (r : Axis I) (m : I → Mark) (C w : Finset I) :=
  tab r fun i => do
    let x ← read m i
    let h ← bit C i
    test h (fun _ => do let z ← bit w i; adjust x z) (fun _ => ref x)

def renew (r : Axis I) (m : I → Mark) :=
  tab r fun i => do
    let x ← read m i
    let z ← ref x.z
    ref (Mark.mk z none)

def weights (r : Axis I) (b : I → ℤ) (m : I → Mark) :=
  tab r fun i => do
    let x ← read m i
    let z ← ref x.z
    let a ← read b i
    let u ← intSub a z
    let v ← intAdd u u
    intAdd v v

theorem adjust_val (m : Mark) (cur : Bool) : (adjust m cur).val = m.update cur := by
  simp only [adjust,bind_val,fresh_val,test_val,ref_val,intAdd,intSub,Mark.update]

theorem adjust_time (m : Mark) (cur : Bool) : (adjust m cur).time ≤ 22 := by
  have h := fresh_time m cur
  simp only [adjust,bind_time,test_time,ref_time,intAdd,intSub,ite_self]
  split <;> omega

omit [Fintype I] in
theorem revise_val (r : Axis I) (m : I → Mark) (C w : Finset I) :
    (revise r m C w).val = audit m C w := by
  ext i
  simp [revise,tab_val,bind_val,Pulse.read,bit,test_val,adjust_val,audit,Chart.record,Bits.flag]

omit [Fintype I] in
theorem revise_time (r : Axis I) (m : I → Mark) (C w : Finset I) :
    (revise r m C w).time ≤ 4+r.len*40 := by
  apply tab_le (n:=36)
  intro i
  simp only [bind_time,bind_val,Pulse.read,bit,test_time,ref_time]
  have := adjust_time (m i) (decide (i ∈ w))
  split <;> omega

theorem renew_val (r : Axis I) (m : I → Mark) :
    (renew r m).val = fun i => Mark.restart (m i).z := rfl

theorem renew_time (r : Axis I) (m : I → Mark) :
    (renew r m).time ≤ 4+r.len*11 :=
  tab_le r (n:=7) fun _ => le_rfl

theorem weights_val (r : Axis I) (b : I → ℤ) (m : I → Mark) :
    (weights r b m).val = weight b m := by
  ext i
  simp only [weights,tab_val,bind_val,ref_val,intSub,intAdd,Pulse.read,weight,marked,Scaling.price]
  ring

theorem weights_time (r : Axis I) (b : I → ℤ) (m : I → Mark) :
    (weights r b m).time ≤ 4+r.len*25 :=
  tab_le r (n:=21) fun _ => le_rfl


end
end FastLDMI.Tier.Flux
