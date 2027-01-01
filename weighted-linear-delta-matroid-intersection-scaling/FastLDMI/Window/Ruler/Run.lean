import FastLDMI.Window.Ruler.Seek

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

theorem seek_ok (q : Trial B S F k n r ask)
    (h : j₁ ≤ fuel) (m : n+1 ≤ j₀ * 2^j₁) (z : 0 < j₀) (y : Ready B S F k j₀) :
    let a := seek ask k n fuel j₀
    Answer B S F k a.value ∧ a.cost ≤ fare r j₁ a.value := by
  induction fuel generalizing j₀ j₁ with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [pow_zero,mul_one] at m
    obtain ⟨a,t⟩ := short_pay q y (.inr m) 0
    exact ⟨a,(Nat.add_le_add_left (show 6 ≤ 20 by omega) _).trans t⟩
  | succ f ih =>
    rw [seek]
    by_cases h₀ : k ≤ j₀ ∨ n+1 ≤ j₀
    · rw [if_pos h₀]
      exact short_pay q y h₀ _
    rw [if_neg h₀]
    obtain ⟨a,t⟩ := q.run j₀ z (by omega)
    by_cases g : (ask j₀).value < j₀
    · rw [if_pos g]
      have w := a.expand g (show j₀ ≤ k by omega)
      have c := ask_pay t (y _ w)
      refine ⟨w,?_⟩
      apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
      exact Nat.add_le_add c (show 30 ≤ 40 by omega)
    rw [if_neg g]
    have u : (ask j₀).value = j₀ := by have := a.bound;omega
    rw [u] at a
    have w := next (show j₀ ≤ k by omega) a
    cases j₁ with
    | zero => simp only [pow_zero,mul_one] at m;omega
    | succ j =>
      have e : n+1 ≤ (j₀+j₀)*2^j := m.trans_eq (by ring)
      obtain ⟨d,g⟩ := ih (Nat.le_of_succ_le_succ h) e (by omega) w
      have i := ask_pay t (y _ d)
      refine ⟨d,?_⟩
      unfold fare at g ⊢
      dsimp only [steps,List.length_nil,List.length_cons]
      rw [Nat.succ_mul]
      omega

def rounds (n : ℕ) := (n+1).log2 + 1

theorem trial (q : Trial B S F k n r ask) :
    let a := seek ask k n (n+1) 1
    Answer B S F k a.value ∧ a.cost ≤ fare r (rounds n) a.value := by
  have h : rounds n ≤ n+1 := (Nat.log2_lt (by omega)).mpr (Nat.lt_two_pow_self)
  have m : n+1 ≤ 1*2^rounds n := by
    rw [one_mul]
    exact ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).le
  exact seek_ok q h m (by omega) start

end Ruler

end
end FastLDMI.Gliding
