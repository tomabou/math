import FastLDMI.DTree.Rapid.Scale
import FastLDMI.DTree.Rapid.Selection
import FastLDMI.DTree.Rapid.Smear
import FastLDMI.DTree.Rapid.Window

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

variable [DecidableEq K] {W : Window (Slots T I R) K} {s : Finset (Slots T I R)}

/-! # Reconstructing all accepted exchanges by one principal operation -/

def remake (p : Online.Layout g T R) (g₀ : Kernels) (v : Index s)
    (l : List I) (h : sites p l ⊆ s)
    (W : Window (Slots T I R) K) (r : Replies g K) : Result (LDMI.Mat s K) :=
  let a := W.fetch s v
  let b := smear p v r l h a.value
  let t := pivotSet p l v
  let y := Index.run g₀ v b.value t.value
  ⟨y.value.2,a.cost+b.cost+t.cost+y.cost+steps [
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.read,.write]⟩

def redo (n m k : ℕ) := 400*((n+1)+(m+1)^2+(k+1)^2)

private theorem cost {a b t y : ℕ} (p : 1 ≤ U)
    (z : a ≤ 37*(k+1)^2) (x : b ≤ 4+80*m*(k+1))
    (r : t ≤ 33+8*n+27*m+10*k) (q : (y:ℝ) ≤ U*((2*(k+1)^2:ℕ):ℝ)) :
    ((a+b+t+y+28:ℕ):ℝ) ≤ U*(redo n m k:ℝ) := by
  have c : 37*(k+1)^2 + (4+80*m*(k+1)) + (33+8*n+27*m+10*k) + 28 + 2*(k+1)^2 ≤
      redo n m k := by
    unfold redo
    linarith only [two_mul_le_add_sq m k, Nat.zero_le n, Nat.zero_le (m^2),
      Nat.zero_le (k^2), Nat.zero_le m, Nat.zero_le k]
  have b₀ := units p (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add z x) r) 28)
  have b₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr c)
    (zero_le_one.trans p)
  rw [Nat.cast_add,mul_add] at b₁
  have f := (add_le_add b₀ q).trans b₁
  rw [← Nat.cast_add] at f
  convert f using 2
  omega

theorem remake_ok (h : MM.Realizes g₀ ε S T' C D) (sc : Density C D ε p.slots.len U)
    (v : Index s) (z : sites p l ⊆ s) (e : W.Agrees s Z)
    (a : Alt Z) (b : Alt Z₁) (u : Pivot (spray p r l Z) (swaps T R l) Z₁) :
    (remake p g₀ v l z W r).value = clip s Z₁ ∧
      ((remake p g₀ v l z W r).cost:ℝ) ≤ U*(redo p.slots.len (mass g l) v.len:ℝ) := by
  obtain ⟨a₀,t₀⟩ := Window.fetch_ok e v
  obtain ⟨a₁,t₁⟩ := smear_ok p v r l z a
  obtain ⟨a₂,t₂⟩ := pivotSet_ok p l v
  have c : v.len ≤ p.slots.len := by rw [Index.length,Index.length,Fintype.card_coe]; exact card_le_univ _
  obtain ⟨k,t₃⟩ := sc.pivot h v c (clip s (spray p r l Z)) (part s (swaps T R l))
  have k' := clip_pivot u ((swaps_le p l).trans z)
  obtain ⟨w,x⟩ := pivot_is k' (alt_clip s (spray_alt p r l a)) (alt_clip s b)
  dsimp only [remake]
  rw [a₀,a₁,a₂]
  exact ⟨x _ (k.swap (k.regular.mpr w)),cost sc.large t₀ t₁ t₂ t₃⟩

end Rapid

end
end FastLDMI.DTree
