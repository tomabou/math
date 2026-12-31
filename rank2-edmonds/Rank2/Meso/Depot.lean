import Rank2.Meso.Channels
import Rank2.Meso.Port

/-! An on-demand depot for all summary predicates and trial movements. -/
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

def cost : ℕ := 600

theorem get_bound {k : ℕ} (hk : k ≤ c) : getW k d w s ≤ getW c d w s :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hk)

theorem budgets (ha : a ≤ b) : 20*width a ≤ cost*width b := by
  unfold cost width;omega

theorem depot (hr : Room m n p b d w H) (ha : a ≤ b) :
    ∃ q : Depot (DeskInput m n p a) m (Channel p) Unit,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R → Dense g h L C R →
      ∀ (x : Fin m → K) (v u : Probe p K),
      Stage.Bounded g h x → Small g h (R*v) → Small g h (R*u) →
      Delayed g q (A,x,R*v,R*u) (Board.place C R v u) x (cost*width b)
        (entryH a h+striped m H h) (getW cost d w) := by
  choose q hq using (fun B : Support m => fetch hr ha (Component.points B))
  refine ⟨⟨.seq .snd .fst,base m n p a,fun B => display (Component.points B) (q B)⟩,?_⟩
  intro K _ _ g h A L C R hA hd x v u hx hv hu
  have hl : h ≤ entryH a h + striped m H h := by unfold entryH;omega
  have hm := probe_bounds hd hx hv hu
  exact ⟨⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx.mono hl⟩,
    fun i => (base_ok hA hv hu x i).weaken (budgets ha) (Nat.le_add_right ..),
    ⟨hm.center.mono hl,hm.core.mono hl,hm.right.mono hl⟩,
    fun B => (display_ok hr (hq B) hA x v u).weaken
      (get_bound (by decide : 529 ≤ cost)) (Nat.le_add_left ..)⟩

end Delay
end Rank2.Meso
