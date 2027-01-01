import FastLDMI.Tier.Tail.Finish
import FastLDMI.Numeric.Dynamic.Margin

/-! # Medium preparation frame for a concrete pulse solver -/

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

def frame (cfg : Solver T I K) (γ N L : ℕ) (loc : Site T I K) (A : Mat (Axes T I) K)
    (α : I → ℤ) (y : Face T I K) (f : Snapshot T I K) :
    Margin.Frame I (Progress T I K) (Memory T I K) where
  origin := f.saved.saved
  old := y.marks
  original := potential cfg γ N f
  bits := Progress.bits
  stored := fun x => potential cfg γ N x.now.snap
  sound := Good cfg γ N A α y f
  result := Prepared cfg γ N loc A α y L
  saved := fun u => u.snap.saved.saved
  marks := Memory.marks
  reserve := fun u => potential cfg γ N u.snap

theorem specification (g : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y) (b : loc.accepts f.tree)
    (w : Funded cfg γ N₀ f) (l : 0<L) (h : 8*L ≤ cfg.threshold) (ratio : 1≤R₁)
    (D₁ : ℕ) :
    Margin.Spec (tasks cfg π α) (frame cfg γ N₀ L loc A α y f) (display y f)
      cfg.threshold R₁ D₁ L (3*κ) := by
  have paid : 4*unit cfg γ N₀ ≤ 3*κ := by have := p.enough; omega
  refine ⟨?_,?_,?_⟩
  · obtain ⟨c,k,t⟩ := started g a v w h paid
    let q := startAt cfg α (display y f,8*L)
    exact ⟨q.val.1,q.val.2,q.time,⟨rfl,rfl⟩,⟨c,k⟩,t⟩
  · intro x s i old le ceil
    have d : s ≤ R₁*s := Nat.le_mul_of_pos_left _ ratio
    obtain ⟨c,k,t⟩ := expanded g a v (x₀:=x) old.1 d ceil
    let q := stepAt cfg α (x,R₁*s)
    refine ⟨q.val.1,q.val.2,q.time,⟨rfl,rfl⟩,⟨c.state,k⟩,c.stable,?_⟩
    exact t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ paid) _)
  · intro x z s i j cost old le ceil go hz cheap
    have d : s ≤ R₁*s := Nat.le_mul_of_pos_left _ ratio
    have r := (expanded g a v (x₀:=x) old.1 d ceil).1
    have eq : (stepAt cfg α (x,R₁*s)).val.1 = z := congrArg Prod.fst go.1
    rw [eq] at r
    obtain ⟨o,k,j,t⟩ := r.complete g p a v b l le ceil i
    let q := finishAt cfg π α (z,s,i)
    exact ⟨q.val,q.time,⟨rfl,rfl⟩,o,k,j,t⟩

end
end FastLDMI.Tier.Tail
