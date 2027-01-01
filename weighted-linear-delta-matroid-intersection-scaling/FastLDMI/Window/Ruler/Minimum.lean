import FastLDMI.Window.Ruler.Scale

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

def minimum (F : Finset W) (q : W → Option ℕ) : List W → Result (Option ℕ)
  | [] => ⟨none,steps [.read,.jump,.read,.write]⟩
  | i::l =>
    let a := minimum F q l
    let b := if i ∈ F then
      match q i with
      | some n => Numeric.Tree.pushBound n a.value
      | none => a.value
      else a.value
    ⟨b,a.cost+steps [
        .read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,
        .read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,
        .read,.read,.read,.read,.jump,.read,.read,.read,.write,.write]⟩

def quoted (F : Finset W) (q : W → Option ℕ) (l : List W) (k : ℕ) :=
  ∃ i ∈ l, i ∈ F ∧ q i = some k

theorem minimum_ok (F : Finset W) (q : W → Option ℕ) (l : List W) :
    Numeric.Tree.Least (quoted F q l) (minimum F q l).value ∧
      (minimum F q l).cost ≤ 4+30*l.length := by
  induction l with
  | nil =>
    refine ⟨⟨fun _ h => ?_,?_⟩,le_rfl⟩
    · cases h
    simp [quoted]
  | cons i l ih =>
    refine ⟨?_,?_⟩
    · rw [minimum]
      dsimp only
      by_cases k : i ∈ F
      · rw [if_pos k]
        cases e : q i with
        | none =>
          rw [show quoted F q (i::l) = quoted F q l by
            funext x;apply propext;simp [quoted,e] <;> grind]
          exact ih.1
        | some n =>
          rw [show quoted F q (i::l) = fun x => quoted F q l x ∨ n = x by
            funext x;apply propext;simp [quoted,e] <;> grind]
          exact ih.1.push _
      rw [if_neg k,show quoted F q (i::l) = quoted F q l by
        funext x;apply propext;simp [quoted];grind]
      exact ih.1
    rw [List.length_cons]
    change (minimum F q l).cost+30 ≤ _
    omega

theorem least (w : Axis W) (F : Finset W) (q : W → Option ℕ) :
    Numeric.Tree.Least (fun x => ∃ i ∈ F, q i = some x) (minimum F q w.indices).value := by
  have h := (minimum_ok F q w.indices).1
  rw [show quoted F q w.indices = fun x => ∃ i ∈ F, q i = some x by
    funext x;apply propext;simp [quoted,w.contains]] at h
  exact h

def cap (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (F : Finset W) (q : W → Option ℕ)
    (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) : Result ℕ :=
  let a := minimum F q w.indices
  let b := scale i₀ t₀ α p δ
  ⟨a.value.getD b.value,a.cost+b.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.jump,.read,.write]⟩

theorem cap_cost (w : Axis W) (i₀ : Axis I) (t₀ : Axis T) (F : Finset W) (q : W → Option ℕ)
    (α : I → ℤ) (p : I → Scaling.Mark) (δ : T → ℤ) :
    (cap w i₀ t₀ F q α p δ).cost ≤ 64*(w.len+i₀.len+t₀.len+1) := by
  have h := (minimum_ok F q w.indices).2
  have r := (scale_ok i₀ t₀ α p δ).2
  rw [← show w.len = w.indices.length from rfl] at h
  change (minimum F q w.indices).cost+(scale i₀ t₀ α p δ).cost+20 ≤ _
  omega

end Ruler

end
end FastLDMI.Gliding
