import Rank2.Meso.Modules

/-! Join all the lazy-register services into one handler. The quantified field and data are supplied after the code is fixed. -/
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

variable {Z : ℕ[X]} {E : ℝ}

theorem handler (hr : Room m n p b d w H) (ha : a ≤ b)
    (hp : Parts c E ε) (he : E ≤ D) (hz : Space c Z P)
    (moves : ∀ (s : ℕ) (σ : Fin s ↪ Fin m),
      ∃ q, ServesMove (m := m) (n := n) (p := p) (a := a) q σ d w H D ε P) :
    ∃ q : Handler m n p a,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R → Dense g h L C R →
      Serves q g h (P.eval (h+H+m)) cost b d w D ε P H A L C R := by
  obtain ⟨q,hq⟩ := depot hr ha
  choose l hl using all_columns hr ha (roomLeft hr.west) (View.left m n p a)
  choose z hz' using all_columns hr ha (roomLine m) (View.core m n p a)
  choose r hr' using all_columns hr ha (roomLine m) (View.right m n p a)
  choose j hj' using all_parts hr ha hp he
  choose v hv using moves
  refine ⟨⟨q,(fun I _ _ => l I),(fun I _ _ => z I),(fun I _ _ => r I),
    (fun s I J _ _ _ _ => j s I J),v⟩,?_⟩

  intro K _ _ g h A L C R hA hd
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x v u hx h₁ h₂
    exact (hq K g h A L C R hA hd x v u hx h₁ h₂).weaken le_rfl
      (hz.entry m H h a (ha.trans hr.narrow))
  · intro I _ _ f hi
    exact column_read hz (hl I f hi) (View.left_ok hA)
  · intro I _ _ f hi
    exact column_read hz (hz' I f hi) (View.core_ok hA)
  · intro I _ _ f hi
    exact column_read hz (hr' I f hi) (View.right_ok hA)
  · intro s I J _ _ _ _ e f hs hi hj
    exact ((hj' s I J e f hs hi hj).read K g A h C (View.core_ok hA)).weaken le_rfl
      (hz.part m H h)
  · intro s σ
    exact hv s σ K g h A L C R hA hd

end Delay
end Rank2.Meso
