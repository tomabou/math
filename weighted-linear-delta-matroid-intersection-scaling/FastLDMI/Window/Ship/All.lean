import FastLDMI.Window.Ship.Tariff

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ship
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry Recode Dock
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
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U] {w : W}
    {C : Finset (Axes T I)} {e : U → Axes T I} {g : Axes T I → U}
    {s : Finset U} {v : Axis U} {p : U} {Y₀ : Store U K} {H H₀ : Polar.Change U K}
    {A₀ : Matrix U U K} {κ m b r : ℕ} {j₀ : ℤ}
    {y₀ : Numeric.Face T I K} {α : I → ℤ} {f : Tier.Install.Snapshot T I K}
    {data : LDMI.Check.Data T I} {order : List W}
    {Q : Arbor.Input (Axes T I) K}

variable [DecidableEq K] {w₀ : Axis W} {v₀ : Axis (Axes T I)} {t₀ : Axis T} {i₀ : Axis I}
open Shelf

variable {w₁ : W} {d₀ : W → ℕ} {q : W → Option ℕ}

variable [Fintype W]

def estimate (w₀ : Axis W) (v₀ : Axis (Axes T I)) (β : MM.Bank)
    (B : Numeric.Tree T W) (D : MatrixD (Axes T I) W) (x : Store (Axes T I) K)
    (t : Finset T) (F : Finset W) (q : W → Option ℕ) :=
  Cells.tab w₀ (Cells.ifHere F (sample w₀ v₀ β B D x t q) 0)

theorem build {p : W → Result ℕ} (a : ∀ w ∈ F, Score B S w q (p w).value) :
    B.Width S F true q (Cells.tab w₀ (Cells.ifHere F p 0)).value := by
  have d (i) (j : i ∈ F) :
      (Cells.tab w₀ (Cells.ifHere F p 0)).value i = (p i).value := Cells.ifHere_eq _ _ _ _ j
  refine ⟨?_,?_,?_,?_,?_,by simp,by simp⟩
  · intro i k;rw [Cells.tab_at,Cells.ifHere,if_neg k]
  · intro i k;rw [d i k];exact (a i k).pos
  · intro i k;rw [d i k];exact (a i k).bound
  · intro i k;rw [d i k];exact (a i k).safe
  intro _ i k;rw [d i k];exact (a i k).event

theorem estimate_ok (a : Flight.Fleet β ε γ) (p : w₀.len ≤ 2*N) (m : v₀.len+1 ≤ N)
    (h₀ : N ≤ data.M^2) (h₁ : rate γ ε N ≤ κ)
    (all : ∀ e, e ∈ order) (h : Numeric.Valid A α B y₀)
    (q₀ : Start B D y₀.chart x X n) (z : Numeric.Query data B y₀ F true none) :
    let t := B.limit none order
    let r := estimate w₀ v₀ β B D x y₀.chart.live F t
    B.Width y₀.chart F true t r.value ∧ r.cost+100 ≤ κ*N*data.M*N := by
  let f₀ := sample w₀ v₀ β B D x y₀.chart.live (B.limit none order)
  have t (i) (j : i ∈ F) := sample_ok a p m all h q₀ z j
  refine ⟨build (p:=f₀) (fun _ j => (t _ j).1),?_⟩
  have k (i) (j : i ∈ F) : (f₀ i).cost ≤
      unit γ ε N data.M * (Distance.size B D i+1) := by
    have r : Distance.size B D i+1 ≤ N := by
      rw [v₀.length_eq] at m
      exact (Nat.succ_le_succ (card_le_univ _)).trans m
    refine (t i j).2.trans ((Nat.le_add_right _ 100).trans ((amount r h₀).trans ?_))
    unfold unit
    gcongr
    omega
  have f₁ := sum_le_sum k
  rw [←mul_sum] at f₁
  have f₂ := total m p q₀ (Ruler.independent z).2.1
  have f₃ := f₁.trans (Nat.mul_le_mul_left _ f₂)
  refine le_trans ?_ (covered h₁ (by omega) h₀)
  change (Cells.tab w₀ (Cells.ifHere F f₀ 0)).cost + 100 ≤ _
  rw [Cells.tab_if]
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  omega

end Ship

end
end FastLDMI.Gliding
