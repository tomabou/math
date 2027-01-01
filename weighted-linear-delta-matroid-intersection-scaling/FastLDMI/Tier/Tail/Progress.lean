import FastLDMI.Tier.Tail.Chain
import FastLDMI.Numeric.Dynamic.Margin

/-! # The two support masks retained by the widening loop -/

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



structure Progress (T I K : Type) where
  first : Finset I
  previous : Finset I
  now : Memory T I K

def Progress.bits (x : Progress T I K) := x.now.snap.saved.saved

def report (b : Axis I) (o : Finset I) (u v : Memory T I K) :
    Pulse (Progress T I K × ℕ) := do
  let f ← ref u.snap
  let z ← ref f.saved
  let previous ← ref z.saved
  let g ← ref v.snap
  let w ← ref g.saved
  let y ← ref w.saved
  let m ← ref v.marks
  let a ← Flux.candidates b m o y
  let n ← snd a
  let p ← ref (Progress.mk o previous v)
  Pulse.join p n

def startAt (cfg : Solver T I K) (α : I → ℤ) (x : Memory T I K × ℕ) := do
  let u ← fst x
  let h ← snd x
  let f ← ref u.snap
  let z ← ref f.saved
  let o ← ref z.saved
  let v ← openAt cfg α false h u
  report cfg.right o u v

def stepAt (cfg : Solver T I K) (α : I → ℤ) (x : Progress T I K × ℕ) := do
  let y ← fst x
  let h ← snd x
  let u ← ref y.now
  let o ← ref y.first
  let v ← openAt cfg α false h u
  report cfg.right o u v

theorem report_val (b : Axis I) (o : Finset I) (u v : Memory T I K) :
    (report b o u v).val =
      (Progress.mk o u.snap.saved.saved v,(candidate v.marks o v.snap.saved.saved).card) := by
  simp only [report,bind_val,ref_val,Flux.candidates_val,Pulse.snd,Pulse.join]

theorem report_time (b : Axis I) (o : Finset I) (u v : Memory T I K) :
    (report b o u v).time ≤ 96*(b.len+1) := by
  simp only [report,bind_val,bind_time,ref_time,ref_val,Pulse.snd,Pulse.join]
  have h := Flux.candidates_time b v.marks o v.snap.saved.saved
  omega

theorem start_val (cfg : Solver T I K) (α : I → ℤ) (x : Memory T I K) (d : ℕ) :
    let v := (openAt cfg α false d x).val
    (startAt cfg α (x,d)).val = (report cfg.right x.snap.saved.saved x v).val := rfl

theorem step_val (cfg : Solver T I K) (α : I → ℤ) (x : Progress T I K) (d : ℕ) :
    let v := (openAt cfg α false d x.now).val
    (stepAt cfg α (x,d)).val = (report cfg.right x.first x.now v).val := rfl

theorem start_time (cfg : Solver T I K) (α : I → ℤ) (x : Memory T I K) (d : ℕ) :
    (startAt cfg α (x,d)).time ≤
      120*(cfg.right.len+1) + (openAt cfg α false d x).time := by
  simp only [startAt,bind_time,bind_val,ref_val,ref_time,Pulse.fst,Pulse.snd]
  have h := report_time cfg.right x.snap.saved.saved x (openAt cfg α false d x).val
  omega

theorem step_time (cfg : Solver T I K) (α : I → ℤ) (x : Progress T I K) (d : ℕ) :
    (stepAt cfg α (x,d)).time ≤
      120*(cfg.right.len+1) + (openAt cfg α false d x.now).time := by
  simp only [stepAt,bind_time,bind_val,ref_val,ref_time,Pulse.fst,Pulse.snd]
  have h := report_time cfg.right x.first x.now (openAt cfg α false d x.now).val
  omega

end
end FastLDMI.Tier.Tail
