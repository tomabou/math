import FastLDMI.Window.Ruler.Answer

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

variable {ask : ℕ → Result ℕ} {fuel j₁ : ℕ}

structure Trial (B : Tree T W) (S : Chart T I K) (F : Finset W)
    (k n r : ℕ) (ask : ℕ → Result ℕ) : Prop where
  cap : 0 < k
  run : ∀ m, 0 < m → m ≤ k → Answer B S F m (ask m).value ∧
    (ask m).cost ≤ r * root (min (2*m) (n+1))

def Ready (B : Tree T W) (S : Chart T I K) (F : Finset W) (k j : ℕ) :=
  ∀ d, Answer B S F k d → j ≤ 2*d

theorem start : Ready B S F k 1 := by intro d h; have := h.pos;omega

theorem next (s : j₀ ≤ k) (e : Answer B S F j₀ j₀) : Ready B S F k (j₀+j₀) := by
  intro d h
  by_contra! t
  obtain ⟨i,p,y⟩ := h.event (by omega)
  have := e.safe _ p _ y
  omega

def seek (ask : ℕ → Result ℕ) (k n : ℕ) : ℕ → ℕ → Result ℕ
  | 0,_ =>
    let a := ask k
    ⟨a.value,a.cost+steps [.read,.jump,.read,.read,.read,.write]⟩
  | f+1,j =>
    if k ≤ j ∨ n+1 ≤ j then
      let a := ask k
      ⟨a.value,a.cost+steps [
        .read,.jump,.read,.read,.jump,.jump,.read,.add,.read,.jump,
        .jump,.read,.read,.read,.read,.read,.read,.read,.read,.write]⟩
    else
      let a := ask j
      if a.value < j then
        ⟨a.value,a.cost+steps [
          .read,.jump,.read,.read,.jump,.jump,.read,.add,.read,.jump,
          .jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.jump,.jump,.read,.read,.read,.read,.read,.write]⟩
      else
        let b := seek ask k n f (j+j)
        ⟨b.value,a.cost+b.cost+steps [
          .read,.jump,.read,.read,.jump,.jump,.read,.add,.read,.jump,
          .jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
          .read,.read,.jump,.jump,.read,.read,.read,.read,.read,.read,
          .add,.read,.read,.add,.read,.read,.read,.read,.read,.write]⟩

def fare (r j d : ℕ) := (j+1) * (2*r*root d + 40)

theorem short_pay (q : Trial B S F k n r ask) (y : Ready B S F k j₀)
    (h : k ≤ j₀ ∨ n+1 ≤ j₀) (m : ℕ) :
    Answer B S F k (ask k).value ∧ (ask k).cost+20 ≤ fare r m (ask k).value := by
  obtain ⟨a,t⟩ := q.run k q.cap le_rfl
  have z := y _ a
  have c := root_limit (show min (2*k) (n+1) ≤ 4*(ask k).value by omega)
  have g := t.trans (Nat.mul_le_mul_left _ c)
  refine ⟨a,?_⟩
  unfold fare
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  rw [show 2*r*root (ask k).value = r*(2*root (ask k).value) by ring]
  omega

theorem ask_pay (h : (ask j₀).cost ≤ r * root (min (2*j₀) (n+1)))
    (y : j₀ ≤ 2*d) :
    (ask j₀).cost ≤ 2*r*root d := by
  have c := root_limit (show min (2*j₀) (n+1) ≤ 4*d by omega)
  exact (h.trans (Nat.mul_le_mul_left _ c)).trans_eq (by ring)

end Ruler

end
end FastLDMI.Gliding
