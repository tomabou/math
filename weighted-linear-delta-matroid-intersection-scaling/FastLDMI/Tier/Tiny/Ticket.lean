import FastLDMI.Tier.Tiny.Posted

/-! # Encoding the local solver inputs one array at a time -/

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


structure Ticket (T I : Type) where
  changed : Finset (Axes T I)
  observed : Finset (Axes T I)
  pairing : Axes T I → Axes T I
  old : Axes T I → ℤ
  next : Axes T I → ℤ

def encode (r : Axis (Axes T I)) (b : Axis I) (α : I → ℤ) (m : I → Mark)
    (o z C : Finset I) := do
  let w ← Flux.weights b α m
  let p ← charges r w z
  let d ← Install.delta b o z
  let x ← labels r d
  let y ← labels r C
  let f ← partners r
  let q ← raiseAt r p y
  ref (Ticket.mk x y f p q)

def request (P : Book (Axes T I) K) (C o z : Finset I) :=
  Ticket.mk (axes ∅ (o ∆ z)) (axes ∅ C) P.mate P.pay (newer P C).pay

theorem encode_val (r : Axis (Axes T I)) (b : Axis I)
    (u : Rewrite.Witness P c U p (weight α base)) (o C : Finset I) :
    (encode r b α base o c.saved C).val = request P C o c.saved := by
  have v : Trail.fee T (weight α base) c.saved = P.pay := u.pay.symm
  simp only [encode,bind_val,ref_val,weights_val,charges_val,delta_val,labels_val,
    partners_val,v,raiseAt_val,request,u.mate]

theorem encode_time (r : Axis (Axes T I)) (b : Axis I) (α : I → ℤ) (m : I → Mark)
    (o z C : Finset I) (v : r.len ≤ n) (u : b.len ≤ n) :
    (encode r b α m o z C).time ≤ 40+n*130 := by
  have a := weights_time b α m
  have c := charges_time r (weight α m) z
  have d := delta_time b o z
  have e := labels_time r (o ∆ z)
  have f := labels_time r C
  have k := partners_time r
  have g := raiseAt_time r (Trail.fee T (weight α m) z) (axes ∅ C)
  simp only [encode,bind_time,bind_val,ref_time,weights_val,charges_val,delta_val,labels_val]
  omega

end
end FastLDMI.Tier.Tiny
