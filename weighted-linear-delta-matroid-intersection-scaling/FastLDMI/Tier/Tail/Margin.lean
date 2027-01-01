import FastLDMI.Tier.Tail.Review
import FastLDMI.Tier.Tail.Marked

/-! # The paid widening tasks and their deterministic execution -/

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

variable {D₁ : ℕ}

def prior (r : Axis I) (x : Progress T I K) := do
  let v ← ref x.now
  let m ← ref v.marks
  let o ← ref x.first
  let w ← ref x.previous
  Flux.spots r m o w

def finishAt (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (z : Progress T I K × ℕ × ℕ) : Pulse (Memory T I K) := do
  let x ← fst z
  let i ← snd z
  let s ← fst i
  let u ← ref x.now
  let C ← prior cfg.right x
  let old ← ref x.first
  update cfg π α s old C u

theorem prior_val (r : Axis I) (x : Progress T I K) :
    (prior r x).val = chosen x := Flux.spots_val ..

theorem prior_time (r : Axis I) (x : Progress T I K) :
    (prior r x).time ≤ 48*(r.len+1) := by
  have a (n k : ℕ) (h : k ≤ 4+n*30) : 2+(2+(2+(2+k))) ≤ 48*(n+1) := by omega
  exact a _ _ (Flux.spots_time r x.now.marks x.first x.previous)

theorem finish_val (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (x : Progress T I K) (s n : ℕ) :
    (finishAt cfg π α (x,s,n)).val = (update cfg π α s x.first (chosen x) x.now).val := by
  simp only [finishAt,bind_val,ref_val,Pulse.fst,Pulse.snd,prior_val]

theorem finish_time (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ)
    (x : Progress T I K) (s n : ℕ) :
    (finishAt cfg π α (x,s,n)).time ≤ 64*(cfg.right.len+1) +
      (update cfg π α s x.first (chosen x) x.now).time := by
  have a {n k c : ℕ} (h : k ≤ 48*(n+1)) :
      3+(3+(3+(2+(k+1+(2+c))))) ≤ 64*(n+1)+c := by omega
  simp only [finishAt,bind_time,bind_val,ref_val,ref_time,Pulse.fst,Pulse.snd,prior_val]
  exact a (prior_time ..)

def graphOf {A B : Type} (p : A → Pulse B) : Scaling.Task A B :=
  fun x y t => (p x).val = y ∧ (p x).time = t

theorem graph_det {A B : Type} (p : A → Pulse B) :
    Scaling.Task.Deterministic (graphOf p) :=
  fun a b => ⟨a.1.symm.trans b.1,a.2.symm.trans b.2⟩

def tasks (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) :
    Margin.Tasks (Memory T I K) (Progress T I K) (Memory T I K) :=
  ⟨graphOf (startAt cfg α),graphOf (stepAt cfg α),graphOf (finishAt cfg π α)⟩

def prepare (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) (R₁ D₁ : ℕ) :=
  Margin.prepare (tasks cfg π α) R₁ D₁

theorem unique (cfg : Solver T I K) (π : Pricer T I K) (α : I → ℤ) (R₁ D₁ : ℕ) :
    Scaling.Task.Deterministic (prepare cfg π α R₁ D₁) :=
  Margin.Deterministic.prepare (W:=tasks cfg π α)
    ⟨graph_det _,graph_det _,graph_det _⟩

end
end FastLDMI.Tier.Tail
