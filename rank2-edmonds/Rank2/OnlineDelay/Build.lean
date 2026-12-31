import Rank2.OnlineDelay.Pull
import Rank2.OnlineRect.Part
import Rank2.Meso.Modules

/-! The service uses a single rectangular multiplication kernel
chosen by the requesting epoch. The part reader and the displacements
also use two fixed independent schemes for narrower products. -/
set_option autoImplicit false
namespace Rank2.OnlineDelay
open Online OnlineRect Forest Forest.Stripe Meso Meso.Delay Internal
open Run Polynomial Forest.Circuit
variable {m n p a b d s w H t c : ℕ} {q : Kernel}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A : Held m n p a K} {L : Matrix (Fin n) (Line m) K} {C : Mid m K}
    {R : EntryTable m p K} {σ : Fin s ↪ Fin m} {Z P : ℕ[X]} {D E ε : ℝ}

noncomputable def access (q : Kernel) (m n p d a : ℕ) :
    Depot (DeskInput m n p a) m (Channel p) Unit :=
  ⟨.seq .snd .fst,base m n p a,fun B =>
    display (Component.points B) (load q n p a d (Component.points B))⟩

theorem access_ok {h : ℕ} (hr : Room m n p b d w H) (ha : a ≤ b)
    (hq : Outer q (reach m) (8*b) (8*d) w H) (hA : Base g h A L C R)
    (hd : Dense g h L C R) (x : Fin m → K) (v u : Probe p K)
    (hx : Stage.Bounded g h x) (hv : Small g h (R*v)) (hu : Small g h (R*u)) :
    Delayed g (access q m n p d a) (A,x,R*v,R*u) (Board.place C R v u) x (cost*width b)
      (Delay.entryH a h+striped m H h) (getW cost d w) := by
  have hl : h ≤ Delay.entryH a h + striped m H h := by unfold Delay.entryH;omega
  have hm := probe_bounds hd hx hv hu
  exact ⟨⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hx.mono hl⟩,
    fun i => (base_ok hA hv hu x i).weaken (budgets ha) (Nat.le_add_right ..),
    ⟨hm.center.mono hl,hm.core.mono hl,hm.right.mono hl⟩,
    fun B => (display_ok hr (gets hr ha hq (Component.points B)) hA x v u).weaken
      (get_bound (by decide : 529 ≤ cost)) (Nat.le_add_left ..)⟩

noncomputable def build (V : UniformMM.Config) (z : Schemes) : Service where
  access q m n p b d a :=
    ⟨access q m n p d a,
      fun _ _ _ => cols q (steps d) (View.left m n p a),
      fun _ _ _ => cols q (steps d) (View.core m n p a),
      fun _ _ _ => cols q (steps d) (View.right m n p a),
      fun s _ _ _ _ _ _ => OnlineRect.part V m n p b a s,
      fun _ => change z q n p a d⟩
  materialize := OnlineDelay.total

theorem correct {V : UniformMM.Config} {z : Schemes}
    (hp : OnlineRect.Parts V c D ε) (hm : Moves z E ε Z)
    (hd : 0 < D) (he : 0 < E) (hz : Space c Z P) :
    Correct (build V z) ε cost (D+E) P := by
  refine ⟨by decide,by positivity,?_,?_⟩
  · intro q m n p b d w H hr hq a ha K _ _ g h A L C R hA hd'
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro x v u hx h₁ h₂
      exact (access_ok hr ha hq hA hd' x v u hx h₁ h₂).weaken le_rfl
        (hz.entry m H h a (ha.trans hr.narrow))
    · intro I _ _ f hi
      exact column_read hz (panelCols (g:=steps d) hr ha hq hi (roomLeft hr.west)
        hi (by omega) rfl (View.left _ _ _ _) f) (View.left_ok hA)
    · intro I _ _ f hi
      exact column_read hz (panelCols (g:=steps d) hr ha hq hi (roomLine m)
        hi (by omega) rfl (View.core _ _ _ _) f) (View.core_ok hA)
    · intro I _ _ f hi
      exact column_read hz (panelCols (g:=steps d) hr ha hq hi (roomLine m)
        hi (by omega) rfl (View.right _ _ _ _) f) (View.right_ok hA)
    · intro s I J _ _ _ _ e f hs hi hj
      have hu := hp m n p b a s I J e f hr.narrow ha hs hi hj
      exact (hu.read K g A h C (View.core_ok hA)).weaken
        (by unfold partW;gcongr;linarith) (hz.part m H h)
    · intro s σ
      exact change_ok hr ha hq hz (by linarith : E ≤ D+E) hm σ K g h A L C R hA hd'
  intro q m n p b w H hi hj hb hn hu s hs a ha K _ _ g h A L C R hA
  exact (total_ok hu hb hn hs ha hi hj hA).weaken
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 387 ≤ cost)))
    ((Nat.le_add_right ..).trans (hz.total m H h))

end Rank2.OnlineDelay
