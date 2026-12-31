import Rank2.OnlineFeed.Builder

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest Forest.Space Forest.Space.Builder Forest.Space.Feeder Elim Code Run Polynomial Meso.Delay OnlineRect Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {G p : ℕ} {D ε : ℝ} {P : ℕ[X]} {q s : Kernel} {U : UniformMM.Config}
    [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T] [DecidableEq J]

theorem equipped (hh : Solves U G D ε) (hr : Room m n p b d w H)
    (hq : Outer q (reach m) (8*b) (8*d) w H)
    (hs : OnlineRect.Inner s (reach m) (8*b) (8*d) w H)
    (hi : Fintype.card I ≤ 8*b) (hj : Fintype.card J ≤ 8*width m)
    (ht : Fintype.card T ≤ 8*b) :
    Space.Ready (builder U q s (Fintype.card T) I J T) (8*width m)
      (raw D ε m d w (Fintype.card T)) (H+Fintype.card T+1)
      (8*width (Fintype.card T)) (G*(8*width (Fintype.card T))) := by
  let t := Fintype.card T
  have h₀ := hr.mul.large.trans (work_lower (D:=D) (ε:=ε) (t:=t) hr)
  have h₁ := Nat.mul_le_mul_left 8 hr.narrow
  have h₃ := hr.mul.outer.trans (work_lower (D:=D) (ε:=ε) (t:=t) hr)
  have hm := ht.trans h₁
  have hd := hr.pos
  have hx : t ≤ steps (8*d) t * (8*d) := cover (by omega) _
  have he : steps (8*d) t ≤ steps d t :=
    Nat.add_le_add_right (Nat.div_le_div_left (by omega) hd) _
  have hb : 77*steps (8*d) t*w ≤ raw D ε m d w t :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)).trans (Nat.le_add_right ..)
  have hc : H+steps (8*d) t ≤ H+Fintype.card T+1 := by
    have := Nat.div_le_self t (8*d)
    unfold steps
    change H+_ ≤ H+t+1
    omega
  refine ⟨hi.trans h₁,hj,hm,h₀,
    (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul hj hi).trans h₃),
    (Nat.mul_comm ..).le.trans ((Nat.mul_le_mul hj ht).trans h₃),
    (Nat.mul_le_mul hm hi).trans h₃,(Nat.mul_le_mul hm ht).trans h₃,
    ?_,solve_ready hh hr hj ht,?_,?_⟩
  · exact (hq.rows (g:=fun _ => steps q.size t) (unitSteps ..) hx hj hi (by rw [hq.size])).weaken hb hc
  · intro r hr
    have hl : Fintype.card (Fin r) ≤ Fintype.card T := by simpa using hr
    exact (hq.rows (g:=fun _ => steps q.size t) (unitSteps ..) (hl.trans hx) hj ht (by rw [hq.size])).weaken hb hc
  · intro r hr
    have hl : Fintype.card (Fin r) ≤ Fintype.card T := by simpa using hr
    change MM.Valid (MM.swap (s.sum J I (Fin r) (steps s.size t))) _ _
    rw [hs.size]
    exact (transposed hs (unitSteps ..) hi hj (hl.trans hx)).weaken hb hc

end Rank2.OnlineFeed

