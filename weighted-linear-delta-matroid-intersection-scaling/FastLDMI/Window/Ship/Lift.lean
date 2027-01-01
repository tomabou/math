import FastLDMI.Window.Boxes.Form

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

def tickets (v : Axis U) (e : U → Axes T I) (B : Numeric.Tree T W)
    (w : W) (t : Finset T) := Cells.mark v fun i =>
  ⟨match e i with
   | inl j => decide (j ∈ t ∧ B.pos j = w)
   | inr _ => false,
   steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.write]⟩

theorem tickets_at (v : Axis U) (e : U → Axes T I) (B : Numeric.Tree T W)
    (w : W) (S : Chart T I K) (i : U) :
    i ∈ (tickets v e B w S.live).value ↔ e i ∈ movers B S {w} := by
  rw [tickets,Cells.mark_mem]
  cases p : e i <;> simp [movers,moving,terms,p]

theorem tickets_time (v : Axis U) (e : U → Axes T I) (B : Numeric.Tree T W)
    (w : W) (t : Finset T) :
    (tickets v e B w t).cost ≤ 4+29*v.len :=
  Cells.mark_le (n:=24) v (fun _ => le_rfl)

def boost (v : Axis U) (a : U → U) (s : Finset U) (y : Store U K) (u : ℤ) :=
  Cells.tab v fun i =>
    ⟨if a i = i ∧ i ∉ s then y.q i + u else y.q i,
      steps [
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.read,
      .read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.jump,.read,.add,
      .write,.read]⟩

def warm (v : Axis U) (a : U → U) (s : Finset U) (y : Store U K) (u : ℤ) :=
  let p := boost v a s y u
  (⟨Tier.Weak.set y p.value y.B,p.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write]⟩ :
    Result (Store U K))

theorem warm_ok (v : Axis U) (a : U → U) (s : Finset U) (y : Store U K) (u : ℤ) :
    (warm v a s y u).value = Dock.ice a s y u ∧
    (warm v a s y u).cost ≤ 20+37*v.len := by
  have p : (boost v a s y u).value = Ferry.height u (Dock.idle a s) y.q := by
    funext i
    simp only [boost,Cells.tab_at,Ferry.height,Dock.idle,decide_eq_true_eq]
  refine ⟨by simp only [warm,p,Dock.ice,Ferry.elevate],?_⟩
  change (boost v a s y u).cost+16 ≤ _
  have q : (boost v a s y u).cost ≤ 4+37*v.len :=
    Cells.tab_le (n:=32) v (fun _ => le_rfl)
  omega

end Ship

end
end FastLDMI.Gliding
