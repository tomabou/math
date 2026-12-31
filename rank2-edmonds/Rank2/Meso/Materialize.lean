import Rank2.Meso.Fetch

/-! A full materialization after crossing the interval width uses the second product envelope. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

theorem materialized (he : Envelope (8*width m) (8*width m) (8*b) w H)
    (hb : 0 < b) (hn : b ≤ width m) (hs : s ≤ m) (ha : a ≤ b+s)
    (hi : n ≤ 4*width m) (hj : p ≤ 4*width m) :
    ∃ q : Code (Held m n p a) (Tables n p m),
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R →
      Meets (q.run (height g) A) (L,C,R) (applyW 387 b w s) (striped m H h) := by
  obtain ⟨x,hx⟩ := full he hb hn hs ha (roomLeft hi) (roomLine m) (View.left m n p a)
  obtain ⟨y,hy⟩ := full he hb hn hs ha (roomLine m) (roomLine m) (View.core m n p a)
  obtain ⟨z,hz⟩ := full he hb hn hs ha (roomLine m) (roomLeft hj) (View.right m n p a)
  refine ⟨.pair x (.pair y z),?_⟩
  intro K _ _ g h A L C R hA
  have hx' := hx.read K g A h L (View.left_ok hA)
  have hy' := hy.read K g A h C (View.core_ok hA)
  have hz' := hz.read K g A h R (View.right_ok hA)
  rw [Matrix.submatrix_id_id] at hx' hy' hz'
  exact (pair_meets hx' (pair_meets hy' hz')).weaken
    (by unfold getW applyW;ring_nf;omega) (by omega)

end Delay
end Rank2.Meso
