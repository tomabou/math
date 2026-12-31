import Rank2.OnlineFeed.Ready
import Rank2.OnlineFeed.Position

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

variable [DecidableEq I] [DecidableEq T] {h t u : ℕ} {s : Kernel}
    {e : I → J} {y : Bank A I J} {l : Bank A T J}

omit [Address I] in
theorem fallback (hh : Solves U G D ε) (hr : Room m n p b d w H)
    (hc : Feeder.Ceiling G P) (e : I → J) (y : Bank A I J) (l : Bank A T J) :
    ∃ r : Flow A (Extended I J), Feeder.Runs r e y l D ε m b d w H P := by
  by_cases ht : Fintype.card I ≤ 8*b ∧ Fintype.card J ≤ 8*width m ∧ Fintype.card T ≤ 8*b
  · obtain ⟨hi,hj,hu⟩ := ht
    have ht := hr.narrow
    obtain ⟨q,hq⟩ := ready_of_full (I:=I) (full hr) (hr.mul.large.trans (work_lower hr))
      (by omega) hu (hr.mul.outer.trans (work_lower hr)) hi hj le_rfl
      (solve_ready hh hr hj hu)
    exact ⟨Feeder.load q e y l,fun _ _ _ _ _ _ _ _ _ _ _ _ => Feeder.loaded hc hq⟩
  · exact ⟨.fail,fun hi hj hu => (ht ⟨hi,hj,hu⟩).elim⟩

noncomputable def route (U : UniformMM.Config) (q s : Kernel) (e : I → J)
    (y : Bank A I J) (l : Bank A T J) (ht : t = Fintype.card T) :
    Flow A (Extended I J) :=
  load (builder U q s t I J (Fin t)) e y (fun i j => l (position ht i) j)

omit [Fintype J] [Address I] [Address J] [DecidableEq I] [DecidableEq J] [DecidableEq T] in
theorem spans [Field K] {V : Matrix I J K} {M : Matrix T J K}
    (ht : t = Fintype.card T) (h : Spans V (M.submatrix (position ht) id)) : Spans V M := by
  choose σ hσ using onto ht
  have he : (M.submatrix (position ht) id).submatrix σ id = M := by
    ext i j
    simp [hσ]
  exact he ▸ h.rows σ


omit [DecidableEq T] in
theorem routed (hh : Solves U G D ε) (hr : Room m n p b d w H)
    (hc : Feeder.Ceiling G P)
    (hq : Outer q (reach m) (8*b) (8*d) w H)
    (hs : OnlineRect.Inner s (reach m) (8*b) (8*d) w H)
    (he : t = Fintype.card T) :
    Feeder.Runs (route U q s e y l he) e y l D ε m b d w H P := by
  intro hi hj ht K _ _ g x h u Y M hy hl hn hv hm
  have hx : Fintype.card (Fin t) ≤ 8*b := by simpa [he] using ht
  have ha := equipped hh hr hq hs hi hj hx
  have hp := loaded hc ha (parse_fee hr hj hx) hy (hl.rows (position he) id)
    hn hv (fun i j => hm _ _)
  rw [Fintype.card_fin] at hp
  refine (hp.change ?_).weaken (le_of_eq (congrArg (Feeder.work D ε m d w) he)) le_rfl
  intro i V hr
  exact ⟨hr.bound.trans (by rw [Fintype.card_fin,he]),hr.normal,hr.source,hr.kept,
    spans he hr.incoming,hr.modified⟩

end Rank2.OnlineFeed

