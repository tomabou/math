import Rank2.Meso.Panels

/-! Extract the requested left and right strips in one charged packet. The common maps are used for the core on both axes. -/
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

theorem roomLeft (hn : n ≤ 4*width m) : Fintype.card (Fin n) ≤ reach m := by
  rw [Fintype.card_fin];unfold reach;omega

theorem roomLine (m : ℕ) : Fintype.card (Line m) ≤ reach m := by
  rw [line_size];unfold reach width;omega

def packet (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (σ : Fin s ↪ Fin m) : Change m n p s K :=
  let e := Bundle.atLine σ
  (L.submatrix id e,C.submatrix id e,C.submatrix e id,R.submatrix e id)

abbrev Fetch (m n p a s : ℕ) := Code (Held m n p a) (Change m n p s)

def Gets (σ : Fin s ↪ Fin m) (q : Fetch m n p a s) (t H : ℕ) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
    Base g h A L C R →
    Meets (q.run (height g) A) (packet L C R σ) t (striped m H h)

theorem fetch (hr : Room m n p b d w H) (ha : a ≤ b) (σ : Fin s ↪ Fin m) :
    ∃ q : Fetch m n p a s, Gets σ q (getW 516 d w s) H := by
  have hs : s ≤ m := by simpa using Fintype.card_le_of_embedding σ
  have h₁ : s ≤ reach m := by unfold reach width;omega
  have h₂ : Fintype.card (Line s) ≤ reach m := by rw [line_size];unfold reach width;omega
  have h₃ : Fintype.card (Line s) ≤ 8*s := by rw [line_size];omega
  let e := Bundle.atLine σ
  obtain ⟨x,hx⟩ := hr.columns ha h₁ (roomLeft hr.west) h₂ h₃ (View.left m n p a) e
  obtain ⟨y,hy⟩ := hr.columns ha h₁ (roomLine m) h₂ h₃ (View.core m n p a) e
  obtain ⟨z,hz⟩ := hr.rows ha h₁ (roomLine m) h₂ h₃ (View.core m n p a) e
  obtain ⟨u,hu⟩ := hr.rows ha h₁ (roomLeft hr.east) h₂ h₃ (View.right m n p a) e
  refine ⟨.pair x (.pair y (.pair z u)),?_⟩
  intro K _ _ g h A L C R hA
  have hx' := hx.read K g A h L (View.left_ok hA)
  have hy' := hy.read K g A h C (View.core_ok hA)
  have hz' := hz.read K g A h C (View.core_ok hA)
  have hu' := hu.read K g A h R (View.right_ok hA)
  exact (pair_meets hx' (pair_meets hy' (pair_meets hz' hu'))).weaken
    (by unfold getW;ring_nf;omega) (by omega)

end Delay
end Rank2.Meso
