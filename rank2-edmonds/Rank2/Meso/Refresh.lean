import Rank2.Meso.Replenish

/-! From the declared room for a cache, construct a complete refresh program before the field and input matrices are fixed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Matrix Run Code Pencil Polynomial
open Forest Internal Transfer
open Forest.Stripe

open Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] {e f : Finset J}
    {M N : Matrix I J K} {B : ℕ} {P' : ℕ[X]} {q : Handler m n p a}
    {L' : Matrix (Fin n) (Line m) K} {C' : Mid m K} {R' : EntryTable m p K}

def DeliversRefresh (z : Refresh m n p a s I e f) (g : Gauge K) (h : ℕ)
    (A : Held m n p a K) (F : Change m n p s K) (M N : Matrix I J K)
    (c d w H : ℕ) (P' : ℕ[X]) :=
  Meets (z.run (height g) (A,F,M.submatrix id Subtype.val))
      (N.submatrix id Subtype.val) (refreshW c d w s (f \ e).card) (P'.eval (h+H+m))

theorem supply (hr : Room m n p b d w H) (hi : Fintype.card I ≤ reach m)
    (hj : Fintype.card J ≤ reach m)
    {v₀ v₁ : Marks J} (h₀ : v₀.For e w) (h₁' : v₁.For f w)
    (he : e.card ≤ 8*b) (h' : f.card ≤ 8*b) (hs : s ≤ m)
    (o : Update m n p s I J) (z : Refill m n p a I J) :
    ∃ r : Refresh m n p a s I e f,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K) (M N : Matrix I J K)
      (c : ℕ) (P P' : ℕ[X]),
      Rates P P' → Low g h (Change m n p s) F → o.Holds g h F M N →
      Small g h M → Small g h N →
      Meets ((z (f \ e)).run (height g) A) (N.submatrix id Subtype.val)
        (getW c d w (Fintype.card (f \ e : Finset J))) (P.eval (h+H+m)) →
      DeliversRefresh r g h A F M N c d w H P' := by
  obtain ⟨ht,hb⟩ := expand hr.mul (show s ≤ reach m by unfold reach width;omega)
  have h₁ : Fintype.card e ≤ 8*b := by rwa [Fintype.card_coe]
  have h₂ : Fintype.card (Line s) ≤ steps d s * (8*d) :=
    covers hr.pos (by rw [line_size];omega)
  have h₃ := h₁.trans (hr.controls (a := 0) (Nat.zero_le _)).2
  have h₄ : Fintype.card (Line s) ≤ reach m := by rw [line_size]; unfold reach width;omega
  obtain ⟨u,hu⟩ := rate ht.mbd hb hi h₁ h₂ hi h₃ h₄
  exact ⟨renew v₀ v₁ o u z,fun _ _ _ _ _ _ _ _ _ _ _ _ hp hf ho hm _ hz =>
    renew_ok hr hi hj h₀ h₁' h' hs hp hf ho hm hu hz⟩

omit [Fintype J] in
theorem remainder (hr : Room m n p b d w H) (he : f.card ≤ 8*b) (e : Finset J) :
    Fintype.card (f \ e : Finset J) ≤ 8*width m := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_card Finset.sdiff_subset).trans
    (he.trans (Nat.mul_le_mul_left _ hr.narrow))

end Rank2.Meso.Cache
