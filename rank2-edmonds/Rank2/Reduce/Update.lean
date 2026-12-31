import Rank2.Reduce.Enlarge
import Rank2.Forest.Stationary

/-! Restarting a shifted instance does not require carrying a table
of successive inverses. One trial point and a static forest suffice. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

namespace Layout
variable {s t : Layout m q} {l o : Fin q} {z : Fin q → K} {α β : Fin 2}
open Forest
variable {g : Gauge K} {h b' : ℕ} {Y Y' : Memory q p} {R : EntryTable m p K} {u' u₀ : Probe p K}
    {v' : Fin q → K} {C : Mid q K} {R' : EntryTable q p K}

theorem double_shift {C Z W : Mid q K}
    (hr : Resolves C (scales z) Z)
    (hs : Resolves (advance C Z) (scales (v'-z)) W) (D : EntryTable q p K) :
    regular C (scales v') ∧
    advance (advance C Z) W = advance C (res C (scales v')) ∧
    moveR (advance C Z) W (moveR C Z D) = moveR C (res C (scales v')) D := by
  have ht := hr.compose hs
  rw [← Internal.scales_add,add_sub_cancel] at ht
  refine ⟨ht.regular,?_⟩
  rw [ht.res_eq]
  constructor <;> simp only [advance,moveR,Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc] <;> abel

theorem Parked.updated (hy : Parked g b' s Y B R z u')
    (hr : Station.Result Y Y' g b' h (advance (s.core B) (s.start B z))
      (moveR (s.core B) (s.start B z) (s.right R)) z C R' v' u₀) :
    Parked g b' s Y' B R v' u₀ ∧
    TestMatrix (advance (s.core B) (s.start B v')) (moveR (s.core B) (s.start B v') (s.right R))
      (Y'.forest.Q C (R'*u₀)) := by
  obtain ⟨W,hw,rfl,rfl⟩ := hr.shift
  obtain ⟨hreg,hc,hd⟩ := double_shift (of_regular hy.valid) hw (s.right R)
  have hp := hr.fixed.kept
  have hq := hr.fixed.test
  refine ⟨⟨fun l => (hr.fresh l).trans (max_le le_rfl (hy.center _)),hr.probe,hreg,?_⟩,?_⟩
  · rw [← show advance _ _ = advance _ (s.start B v') from hc,
        ← show moveR _ _ _ = moveR _ (s.start B v') (s.right R) from hd]
    exact hp
  · unfold start
    rw [←hc,←hd]
    exact hq

end Layout
end Rank2.Local
