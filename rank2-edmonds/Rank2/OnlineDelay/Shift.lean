import Rank2.OnlineDelay.Tools
import Rank2.Meso.ShiftSpeed

/-! Narrow movement and a zero test on the corrected rows.
All panels and both elimination problems use the same short size. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect UniformMM Forest Forest.Stripe Meso Meso.Strip Polynomial
variable {m n p s : ℕ} {ε : ℝ}

noncomputable def shift (z : Schemes) (n p : ℕ) (σ : Fin s ↪ Fin m) :=
  movement (tools z m n p s (4*width m) (2*width s)) σ

def Moves (z : Schemes) (D ε : ℝ) (P : ℕ[X]) :=
  ∀ m n p s, n ≤ 4*width m → p ≤ 4*width m →
    ∀ σ : Fin s ↪ Fin m, ∃ w, Shifts σ (shift z n p σ) w P ∧
      (w : ℝ) ≤ D*(width m:ℝ)*(width s:ℝ)^(5/4+ε)

theorem moves (hε : 0 < ε) :
    ∃ z D P, 0 < D ∧ Moves z D ε P := by
  obtain ⟨z,c,f,D,hD,hz⟩ := equipped hε
  obtain ⟨P,hP⟩ := Strip.polynomial c f
  refine ⟨z,(205+15*D)*4*(2:ℝ)^(5/4+ε),P,by positivity,?_⟩
  intro m n p s hn hp σ
  have hu : s ≤ m := by simpa using Fintype.card_le_of_embedding σ
  obtain ⟨w,ha,hw⟩ := hz m n p s (4*width m) (2*width s)
    (by unfold width;omega) (by unfold width;omega)
    (by rw [line_size];unfold width;omega) (by rw [line_size];unfold width;omega)
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin])
  push_cast at hw
  exact ⟨_,movement_ok ha σ (fun h => hP h m s hu),work_bound hε hw⟩

end Rank2.OnlineDelay
