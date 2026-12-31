import Rank2.OnlineFeed.Load
import Rank2.OnlineFeed.Swap

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineFeed
open Online Online.Ordinal
open Forest Forest.Space Forest.Space.Builder Forest.Space.Feeder Elim Code Run Polynomial Meso.Delay OnlineRect Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {G p : ℕ} {D ε : ℝ} {P : ℕ[X]} {q : Kernel} {U : UniformMM.Config}
    [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T] [DecidableEq J]

def Solves (U : UniformMM.Config) (G : ℕ) (D ε : ℝ) : Prop :=
  0 < D ∧ ∀ n : ℕ, 0 < n →
    ∀ (I J : Type) [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J],
    Fintype.card I ≤ n →
    ∃ w, Gauss (OnlineThin.solver U n I J) w (8*n) (G*(8*n)) ∧
      (w:ℝ) ≤ D*((Fintype.card J:ℝ)+n)*(n:ℝ)^(5/4+ε)

theorem possible (he : 0 < ε) : ∃ U G D, Solves U G D ε := by
  obtain ⟨U,G,D,hD,hq⟩ := OnlineThin.speed he
  exact ⟨U,G,D,hD,hq⟩

noncomputable def builder (U : UniformMM.Config) (q s : Kernel) (t : ℕ)
    (I J T : Type) [Fintype I] [Fintype J] [Fintype T]
    [Address I] [Address J] [Address T] [DecidableEq J] : Builder I J T where
  init := q.rows (fun _ => steps q.size t) T J I
  solve := OnlineThin.solver U (width t) T J
  rows r := q.rows (fun _ => steps q.size t) (Fin r) J T
  finish r := MM.swap (s.sum J I (Fin r) (steps s.size t))

theorem solve_ready (hh : Solves U G D ε) (hr : Room m n p b d w H)
    (hj : Fintype.card J ≤ 8*width m) (ht : Fintype.card T ≤ 8*b) :
    Gauss (OnlineThin.solver U (width (Fintype.card T)) T J)
      (raw D ε m d w (Fintype.card T)) (8*width (Fintype.card T))
      (G*(8*width (Fintype.card T))) := by
  have hs := hr.narrow
  have hn : Fintype.card J + width (Fintype.card T) ≤ 20*width m := by
    unfold width at *
    omega
  have hd := hh.1
  have hu : (Fintype.card J:ℝ) + width (Fintype.card T) ≤ 20*width m := by exact_mod_cast hn
  obtain ⟨t,ha,hw⟩ := hh.2 (width (Fintype.card T)) (by unfold width; omega) T J
    (by unfold width; omega)
  have hm : t ≤ solveW D ε m (Fintype.card T) := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact hw.trans (le_trans (by gcongr) (Nat.le_ceil _))
  intro K _ _ g h M hM
  obtain ⟨r,Q,hQ,hv⟩ := ha K g h M hM
  exact ⟨r,Q,hQ.weaken (hm.trans (Nat.le_add_left ..)) le_rfl,hv⟩

omit [Address J] [Address T] [DecidableEq J] in
theorem parse_fee (hr : Room m n p b d w H)
    (hj : Fintype.card J ≤ 8*width m) (ht : Fintype.card T ≤ 8*b) :
    OnlineThin.inspectMore (Fintype.card T) (Fintype.card J) ≤
      raw D ε m d w (Fintype.card T) := by
  have h1 := hr.mul.large
  have h2 := (Nat.mul_le_mul hj ht).trans hr.mul.outer
  have h3 : 0 < w := (by unfold width;omega : 0 < 8*width m).trans_le h1
  have h4 : 77*w ≤ 77*steps d (Fintype.card T)*w :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (unitSteps ..))
  unfold OnlineThin.inspectMore raw
  omega

end Rank2.OnlineFeed

