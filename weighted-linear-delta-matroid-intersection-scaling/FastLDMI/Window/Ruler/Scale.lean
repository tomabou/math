import FastLDMI.Window.Ruler.Infinity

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

def accumulate {V : Type} (a : V → Result ℤ) : List V → Result ℕ
  | [] => ⟨0,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    let v := a i
    let z := accumulate a l
    ⟨v.value.natAbs+z.value,v.cost+z.cost+
      steps [
        .read,.jump,.read,.read,.read,.read,.jump,.read,.jump,.read,
        .add,.read,.read,.add,.read,.read,.read,.add,.write,.write]⟩

theorem accumulate_ok {V : Type} (a : V → Result ℤ) (h : ∀ i, (a i).cost ≤ 20)
    (l : List V) :
    (accumulate a l).value = (l.map (fun i => (a i).value.natAbs)).sum ∧
      (accumulate a l).cost ≤ 4+l.length*40 := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons i l ih =>
    refine ⟨?_,?_⟩
    · simp only [accumulate,List.map_cons,List.sum_cons,ih.1]
    change (a i).cost+(accumulate a l).cost+20 ≤ _
    rw [List.length_cons]
    have := h i
    omega

theorem accumulate_spec {V : Type} [DecidableEq V] [Fintype V]
    (a : V → Result ℤ) (v : Axis V) (h : ∀ i, (a i).cost ≤ 20) :
    (accumulate a v.indices).value = magnitude (fun i => (a i).value) ∧
      (accumulate a v.indices).cost ≤ 4+v.len*40 := by
  obtain ⟨z,r⟩ := accumulate_ok a h v.indices
  rw [←List.sum_toFinset _ v.nodup,show v.indices.toFinset = univ by
    ext i; exact iff_of_true (List.mem_toFinset.mpr (v.contains i)) (mem_univ i)] at z
  exact ⟨z,r⟩

def digit (α : I → ℤ) (p : I → Scaling.Mark) (i : I) :=
  (⟨Scaling.price (α i) (p i).z,steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.add,
      .mul,.write]⟩ : Result ℤ)

def fee (δ : T → ℤ) (t : T) :=
  (⟨δ t,steps [.read,.read,.read,.write]⟩ : Result ℤ)

def scale (i₀ : Axis I) (t₀ : Axis T) (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) :=
  let a := accumulate (digit α p) i₀.indices
  let b := accumulate (fee δ) t₀.indices
  (⟨a.value+b.value+1,a.cost+b.cost+steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.add,.add,.write]⟩ : Result ℕ)

theorem scale_ok (i₀ : Axis I) (t₀ : Axis T) (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) :
    let z := scale i₀ t₀ α p δ
    z.value = ceiling α p δ ∧ z.cost ≤ 40*(i₀.len+t₀.len+1) := by
  obtain ⟨z,r⟩ := accumulate_spec (digit α p) i₀ (fun _ => show 12 ≤ 20 by decide)
  obtain ⟨x,h⟩ := accumulate_spec (fee δ) t₀ (fun _ => show 4 ≤ 20 by decide)
  dsimp only [scale,steps,List.length_cons,List.length_nil]
  rw [z,x]
  exact ⟨rfl,by omega⟩

end Ruler

end
end FastLDMI.Gliding
