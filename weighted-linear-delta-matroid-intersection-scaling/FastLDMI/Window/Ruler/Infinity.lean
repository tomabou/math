import FastLDMI.Window.Ferry.Service

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ruler
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}

variable {α : I → ℤ} {y₀ : Numeric.Face T I K} {δ : T → ℤ} {p : I → Scaling.Mark}
    {κ k m r j₀ : ℕ} {q : W → Option ℕ} {bound : Option ℕ}
    {v₀ : W} {g : ℤ} {order : List W}
    {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W} {i₀ : Axis I}
    {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

def magnitude {V : Type} [Fintype V] (x : V → ℤ) := ∑ i, (x i).natAbs

def ceiling (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) :=
  magnitude (Scaling.marked α (fun i => (p i).z)) + magnitude δ + 1

theorem budget {V : Type} [Fintype V] (x : V → ℤ) (s : Finset V) :
    ∑ i ∈ s, x i ≤ (magnitude x : ℤ) := by
  unfold magnitude
  rw [Nat.cast_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun i _ _ => Nat.cast_nonneg _))
  apply sum_le_sum
  intro i _
  omega

theorem available (q : Numeric.Valid A α B y₀) :
    ∃ d, y₀.chart.valid y₀.chart.live d := by
  obtain ⟨d,t⟩ := q.feasible
  refine ⟨y₀.origin ∆ d,(q.origin.2 _ _).mpr ⟨subset_rfl,?_⟩⟩
  rw [show univ \ y₀.chart.live ∪ y₀.chart.live = univ by ext;simp,
    show y₀.origin ∆ (y₀.origin ∆ d) = d by ext;simp [mem_symmDiff]]
  exact t

theorem infinity (q : Numeric.Valid A α B y₀) (h : B.AtGap y₀.chart v₀ g) :
    g < 2*(ceiling α y₀.marks y₀.chart.price : ℤ) := by
  obtain ⟨i,j,d,_,_,_,_,rfl⟩ := h
  have e : magnitude y₀.chart.fee = magnitude (Scaling.marked α (fun i => (y₀.marks i).z)) := by
    unfold magnitude
    rw [show y₀.chart.fee = _ from q.signs]
    apply sum_congr rfl
    intro i _
    unfold change
    split <;> simp
  have k : magnitude (-y₀.chart.price) = magnitude y₀.chart.price := by simp [magnitude]
  have p := budget y₀.chart.fee d
  have r := budget (-y₀.chart.price) {i,j}
  rw [e] at p
  simp only [k,Pi.neg_apply,sum_neg_distrib] at r
  unfold Chart.gap ceiling
  omega

theorem parity (q : Numeric.Valid A α B y₀) (h : B.AtGap y₀.chart v₀ g) :
    g % 2 = 0 := by
  obtain ⟨i,j,d,o,a,b,c,rfl⟩ := h
  have e := Numeric.Tree.even_fee q.signs d
  have h := q.aligned.same (c.1 (by simp)) (c.1 (by simp)) (a.trans b.symm)
  rw [Chart.gap,sum_pair o]
  omega

end Ruler

end
end FastLDMI.Gliding
