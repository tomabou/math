import NR53.InitLabPeriodMotorReplace
import NR53.InitLabPeriodMotorReply
import NR53.TieLabMeterAgreement

/-! A restored optimal basis can start again with the new marks whatever the observed ticket. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T₀ : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable {w : ℕ} {Z : Selection p} {T : Selection d} {E R : Selection p}
  {sig : Stock.Ticket} {b₀ : NR53.Counts}
open Stock NR53.Interval
variable {W : Snapshot d p h} {q B : NR53.Counts} {τ : ℕ}

section
variable (z : Landing A c u s Y w b sig R T E W q)

include z

theorem Landing.reissue (v : b.2.1 = true)
    (full : Completed A K ∅) (r : 0 < u) (y : s.permit b u = true)
    (a : Mem ℤ) (fee : ∀ i : Fin p, a i.val = markedCost c W.marks i) :
    ∃ j, Position A c u ((s.next b).replaceFees a) W j ∧ (j = 0 ↔ sig.2.2 = true) := by
  cases t : sig.2.2 with
  | true =>
    have h := (z.outcome.waiting t).replaceFees a
    refine ⟨0,h.position z.prepared (funext fee) ?_ z.small,by simp⟩
    rw [z.live]
    exact (z.trial.retry_live t).2
  | false =>
    obtain ⟨h,g,_⟩ := z.outcome.finished v t
    obtain ⟨l,m⟩ := ((z.trial.post.mpr v).permit_regular (z.trial.flags.retry.trans t)).mp y
    have p₀ : u^5 ≤ W.live.card := by rw [z.live]; exact l
    obtain ⟨d,e⟩ := z.fresh v t
    obtain ⟨G,f,k,x⟩ := (g.replaceFees a).launch (funext fee) h full
      ((pow_pos r _).trans_le p₀) d e m
    obtain ⟨j,p,q⟩ := x.beginning e p₀ z.small
    exact ⟨j,q,by simp [p.ne']⟩

theorem Landing.leaves (v : b.2.1 = true) (full : Completed A K ∅)
    (r : 0 < u) (y : s.permit b u = false) (a : Mem ℤ) :
    sig.2.2 = false ∧ W.Ready A c ∧ Header ((s.next b).replaceFees a) W ∧
      (W.live.card < u^5 ∨ separate ((s.next b).replaceFees a).1 = true) := by
  obtain ⟨t,p,h,_⟩ := z.reject v full r y
  refine ⟨t,p,h.replaceFees a,?_⟩
  have l := ((z.trial.post.mpr v).permit_regular (u:=u) (z.trial.flags.retry.trans t))
  have d := mt l.mpr (Bool.eq_false_iff.mp y)
  by_cases n : W.live.card < u^5
  · exact Or.inl n
  right
  rw [z.live] at n
  exact Bool.eq_true_of_not_eq_false (fun m => d ⟨le_of_not_gt n,m⟩)

end

/-! The controller reads exactly the surviving vertices certified by the search. An idle search keeps the old mask. -/
section
variable {δ : ℝ} {κ t : ℕ} {a : Turn F} {e : Engine F κ δ}
  {z : NR53.Interval.Request F} {m : Mem ℕ} {V : Selection p}
open Substitute.Pool (chosen chosen_iff)

theorem run_params (a : Turn F) (m : Mem ℕ) (w : ℕ) :
    (a.runChosen m w).params = a.params := by
  unfold Turn.runChosen
  induction a.steps w with
  | zero => rfl
  | succ n h => exact h

theorem feedback {L : Prices d h} (i : chosen d a.params.2.2.1.2 = S)
    (l : chosen d ((a.runChosen m w).reversal e).answer.2 = T)
    (h : SearchStep κ u t A c L Z E J S K T z ((a.runChosen m w).charges e)) :
    Feedback w (a.feedback e m w) ((a.runChosen m w).charges e) T := by
  refine ⟨min_le_left _ _,?_,rfl,?_⟩
  · change a.arrived w = true ↔ a.steps w = w
    rw [Turn.arrived,decide_eq_true_eq,Turn.remaining,Turn.steps]
    omega
  intro v
  change (a.runChosen m w).retain e v.val = true ↔ v ∈ T
  rw [Turn.retain]
  cases q : (a.runChosen m w).drop e with
  | true =>
    simp only [ite_true,← l,chosen_iff]
  | false =>
    have p : T = S := eq_of_subset_of_card_le h.out.sub (not_lt.mp fun x =>
      Bool.noConfusion (q.symm.trans (h.flags.move.mpr x)))
    simp only [Bool.false_eq_true,ite_false,run_params,p,← i,chosen_iff]

/-! A search and its recovered optimal basis issue the numerical trial at the actual stopping time. -/
theorem Position.received (r : Position A c u s Y w)
    (l : chosen d a.params.2.2.1.2 = Y.live)
    (o : chosen d ((a.runChosen s.feesAt w).reversal e).answer.2 = T)
    (j : SearchStep κ u t A (markedCost c Y.marks) (path s d h (a.steps w))
      Y.marks E Y.chosen Y.live J T z ((a.runChosen s.feesAt w).charges e))
    (q : Posted A c (number s Y (a.steps w)) R T E u ((a.runChosen s.feesAt w).charges e)) :
    Trial A c u s Y w (a.feedback e s.feesAt w) ((a.runChosen s.feesAt w).charges e) R T E :=
  ⟨r,feedback l o j,⟨κ,t,z,J,j⟩,q⟩

theorem Position.judged (r : Position A c u s Y w)
    (l : chosen d a.params.2.2.1.2 = Y.live)
    (o : chosen d ((a.runChosen s.feesAt w).reversal e).answer.2 = T)
    (j : SearchStep κ u t A (markedCost c Y.marks) (path s d h (a.steps w))
      Y.marks (E ∩ V) Y.chosen Y.live J T z ((a.runChosen s.feesAt w).charges e))
    (g : u^5 ≤ t)
    (f : Feasible A (markedCost c Y.marks) (path s d h (a.steps w)) R T)
    (b : R ∩ V = J ∩ V) :
    Trial A c u s Y w (a.feedback e s.feesAt w) ((a.runChosen s.feesAt w).charges e)
      R T (E ∩ V) := by
  exact r.received l o j (Stock.Meter.agreed (X:=number s Y (a.steps w)) (V:=V) j g
    (r.elapse (min_le_left _ _)) f b)

/-! Internal calls require no change of basis between the search and the next width. -/
theorem Landing.next_width (r : Landing A c u s Y w b sig R T E W q)
    (v : b.2.1 = true) (p : sig.1 = false) (n : Position A c u (s.next b) W j) :
    0 < j := by
  apply r.forward v _ n
  obtain ⟨κ,t,v₀,J,z⟩ := r.trial.search
  exact Bool.eq_false_iff.mpr fun y => Bool.noConfusion
    (p.symm.trans (z.flags.move.mpr (r.trial.retry_live y).1))

theorem Landing.frozen (r : Landing A c u s Y w b sig R T E W q)
    (p : sig.2.2 = true) (n : Position A c u (s.next b) W j) (v : i ≤ j) :
    path (s.next b) d h i = path s d h b.1 := by
  have m := (r.outcome.waiting p).retry
  have l := n.course.mode.2.mp m
  rw [show i = 0 by omega,n.course.start,r.fixed p]

end

end Motor
end Bound

end NR53.Branched.Rescan.Period
