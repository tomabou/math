import FastLDMI.Window.Watch.Probe

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace Watch
open Patch Foil DTree Total
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D : Decision V K} {order : List V} {κ : ℕ}
  {z₁ : Trace (H V)} {r : H V → ℕ} {α : H V}
  {E E' : Data (H V) K} {a a' : Papers (H V) K} {s s₀ : State (H V) K}
  {p : Keys (H V)} {g : Notebook (H V) K} {U : Sheet (H V) K}
theorem status (v : Index (H V)) (w : Base m B t)
    (x : s.Closed w.proper.model) {a : Desk (H V) K}
    (g : a.Plays (problem m B t) s univ p) :
    (strikes a v.list).value = false ↔ Stopped m B t := by
  have e := (strikes_ok a v.list).1
  rw [← Bool.not_eq_true,e]
  constructor
  · intro n i k
    obtain ⟨j,b,r⟩ := (Motion.detects_iff w x).mpr k
    exact n ⟨j,v.contains _,(signal_ok g _).mpr ⟨i,b,r⟩⟩
  rintro f ⟨j,_,r⟩
  obtain ⟨i,b,k⟩ := (signal_ok g _).mp r
  exact f i ((Motion.detects_iff w x).mp ⟨j,b,k⟩)

theorem touches_le (D : Data (H V) K) (q : H V → ℤ) (f : H V → ℕ) (s : State (H V) K) :
    (∑ i, dormant D s q f i) ≤ Fintype.card (H V)*Fintype.card (H V) := by
  calc
    _ ≤ ∑ _i : H V, Fintype.card (H V) := by
      apply sum_le_sum; intro i _
      unfold dormant scans
      split_ifs <;> first | exact card_le_univ _ | omega
    _ = _ := by simp

theorem span_le (s₀ s : State (H V) K) (g : Notebook (H V) K) (E : Data (H V) K)
    (x : Store V K) (t : Finset V) (c : ℤ) (a : Papers (H V) K) :
    let n := Fintype.card (H V)
    Total.report (display x t) (augmented x.q c) a s₀ s g ≤
      6*(n+1)^2 + (n+1)*Total.effort E (display x t) a := by
  let n := Fintype.card (H V)
  have d : (Cost.lost a.trace s).card ≤ n := card_le_univ _
  have f : Cost.mergers (display x t) s ≤ n := (Nat.sub_le _ _).trans (card_le_univ _)
  have k : size s - size s₀ ≤ n :=
    (Nat.sub_le _ _).trans ((Nat.le_add_left _ _).trans_eq (Cost.todo s))
  have e : (pairs (augmented x.q c) s).card ≤ n*n :=
    (card_le_univ _).trans_eq (Fintype.card_prod _ _)
  have q : Cost.spent a.clerk a.trace ≤ Total.effort E (display x t) a := by
    unfold Total.effort Bound.reopens;omega
  unfold Total.report Cost.span
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left d 1) q) f) k)) e)
    (touches_le ..))
  dsimp [n]
  ring_nf
  omega

end Watch

end
end FastLDMI.Gliding
