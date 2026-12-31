import Rank2.OnlineRect.Panels
import Rank2.UniformMM.Verified

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Forest.Stripe Meso.Delay
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable {M C : ℕ} {R : UniformMM.Config} {s ε : ℝ}

def small (R : UniformMM.Config) (n : ℕ) : Kernel := ⟨R,n,n⟩

theorem square (h : UniformMM.Solves R C 1 1 1 s) (hn : 0 < n) (hs : 2 ≤ s) :
    ∃ w, Outer (small R n) n n n w (C*n) ∧ Inner (small R n) n n n w (C*n) ∧
      (w:ℝ) ≤ (3*C+99)*(n:ℝ)^s := by
  let w := ⌊(3*C+99)*(n:ℝ)^s⌋₊
  have hw : n*n ≤ w := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (Elim.square_le hn hs).trans (le_mul_of_one_le_left
      (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) C]))
  have hb : Budget n n n w := by
    have hu := (Nat.le_mul_of_pos_left n hn).trans hw
    exact ⟨hn.trans_le hu,hu,hu,hu,hw,hw,hw⟩
  have valid (I J T : Type) [Fintype I] [Fintype J] [Fintype T]
      [Address I] [Address J] [Address T]
      (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) (ht : Fintype.card T ≤ n) :
      Valid (product R n I J T) w (C*n) := by
    obtain ⟨t,hp,hw⟩ := product_speed h hn hs hi hj (ht.trans_eq (side_one n).symm) ht
    exact hp.weaken (Nat.le_floor hw) le_rfl
  exact ⟨w,⟨rfl,hb,fun _ _ _ _ _ _ hj ht => valid _ _ _ (Fintype.card_fin n).le hj ht⟩,
    ⟨rfl,hb,fun _ _ _ _ _ _ hi hj => valid _ _ _ hi hj (Fintype.card_fin n).le⟩,
    Nat.floor_le (by positivity)⟩

structure Strips (R : UniformMM.Config) (N M w H : ℕ) : Prop where
  dmb : ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T], Fintype.card I ≤ M → Fintype.card J ≤ N →
    Fintype.card T ≤ N → Valid ((small R N).rows (fun _ => steps N M) I J T) w H
  mbd : ∀ (I J T : Type) [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Numbered T], Fintype.card I ≤ N → Fintype.card J ≤ N →
    Fintype.card T ≤ M → Valid ((small R N).sum I J T (steps N M)) w H

theorem products (hε : 0 < ε) :
    ∃ (R : UniformMM.Config) (C : ℕ) (D : ℝ), 0 < D ∧
      ∀ N M : ℕ, 0 < N → N ≤ M →
      ∃ t, Strips R N M t (C*N+M+1) ∧ (t:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε) := by
  obtain ⟨R,C,_,hh⟩ := UniformMM.square hε
  let D : ℝ := 3*C+99
  refine ⟨R,C,154*D,by unfold D; positivity,?_⟩
  intro N M hn hm
  obtain ⟨t,ht,hr,hw⟩ := square hh hn (by linarith)
  have ha : C*N+steps N M ≤ C*N+M+1 := by unfold steps; have := Nat.div_le_self M N;omega
  have hb := cover hn M
  refine ⟨77*steps N M*t,⟨?_,?_⟩,?_⟩
  · intro I J T _ _ _ _ _ _ hi hj ht'
    exact (ht.rows (unitSteps ..) (hi.trans hb) hj ht' rfl).weaken le_rfl ha
  · intro I J T _ _ _ _ _ _ hi hj ht'
    exact (hr.sum (unitSteps ..) hi hj (ht'.trans hb)).weaken le_rfl ha
  have hl : (steps N M:ℝ)*N ≤ 2*M := by
    exact_mod_cast ((steps_bound N M).trans (show M+N ≤ 2*M by omega))
  rw [show 9/4+ε = 1+(5/4+ε) by ring,
    Real.rpow_add (by positivity),Real.rpow_one] at hw
  push_cast
  calc
    _ ≤ 77*(steps N M:ℝ)*(D*((N:ℝ)*(N:ℝ)^(5/4+ε))) := by gcongr
    _ = 77*(steps N M*(N:ℝ))*D*(N:ℝ)^(5/4+ε) := by ring
    _ ≤ 77*(2*M:ℝ)*D*(N:ℝ)^(5/4+ε) := by unfold D;gcongr
    _ = _ := by ring

end Rank2.OnlineRect

