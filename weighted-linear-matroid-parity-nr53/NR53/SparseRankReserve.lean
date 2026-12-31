import NR53.ClockShortMarks
import NR53.ClockShortDeadline
import NR53.LadderSeedState
import NR53.ProjectNormalize
import NR53.ViewExecute
import NR53.LadderVisitCost

/-! An unbroken alarm interval preserves hub names and the set of active rows. Opening shears are all zero. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
variable {i : Fin n} {y z : Fin n → F}
variable (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Alarm
variable {u : Alarm.Plan} {d : Alarm.Record}
open Pulse.Journal EchoCheck
open Skew.Hubs.EndTime Wedge.Ladder
variable {f : Reply F} {ρ : Fin n → ℕ} {N : ℕ} {j k : Fin n}
variable (closed₀ : EchoCheck.closed (climb x) = true)
  (read₀ : Pulse.Reading (armed (hopBack x)) (tap (contact x) n) f)

section

include w

include closed₀

theorem no_lift (i : Fin n) : w.peel.coeff i = 0 := by
  rw [← w.registered.scale,scaleBack]
  exact ite_eq_right ((closed_iff _).mp closed₀ i.val (i.isLt.trans_eq w.state.root.data.length.symm))

theorem still_axis (i : Fin n) : w.minus (Skew.axis F i) = Skew.axis F i := by
  simp [w.minus_eq,w.no_lift closed₀]

include v read₀

theorem still_point (i : Fin n) : v.guide.point i = w.guide.point i := by
  apply Fin.ext
  exact (v.view.pin i).symm.trans ((read₀.mark _ (i.isLt.trans_eq v.state.root.data.length.symm)).trans
    ((w.next_mark closed₀ i).trans (w.view.pin i)))

omit closed₀ in
theorem still_rate (i : Fin n) : v.guide.velocity i = w.guide.velocity i :=
  (v.view.speed i).symm.trans ((w.preserved read₀ i).1.trans (w.view.speed i))

omit closed₀ in
theorem still_active (i : Fin n) : v.guide.active i ↔ w.guide.active i := by
  rw [← v.guide.falls,← w.guide.falls,w.still_rate v read₀]

end

/-! Zero opening shears identify the next row projection with coordinate restriction, even if new guide coefficients are nonzero. -/
section

include w

include closed₀

theorem frozen_project (y : Fin n → F) :
    w.project y = restrictAxes w.guide.active y := by
  conv_lhs =>
    rw [← columns y,map_sum]
  conv_rhs =>
    rw [← columns y,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,map_smul]
  have h := w.project_minus (Skew.axis F i)
  rw [w.still_axis closed₀] at h
  rw [h]

include v read₀

theorem frozen_axis (a : w.guide.active i) :
    w.project (v.guide.vec i) = Skew.axis F i := by
  rw [w.frozen_project closed₀]
  funext l
  change (if w.guide.active l then v.guide.vec i l else 0) = _
  split
  next t =>
    have u := v.guide.at_active ((w.still_active v read₀ l).mpr t) i
    rwa [Guide.normalized,ite_eq_left ((w.still_active v read₀ i).mpr a)] at u
  next t => simp [Skew.axis,show l ≠ i by rintro rfl;exact t a]

theorem frozen_source (a : w.guide.velocity i = 1) : v.oldRow i = w.oldRow i := by
  have h := w.cross_base (Guide.passive_ax a)
  rw [w.still_axis closed₀,dot_axis,dot_axis] at h
  rw [v.input_contact ((w.still_rate v read₀ _).trans a)]
  exact h

end

/-! Active-to-passive entries between different clusters are inherited exactly. -/
section

include w

omit w in
theorem point_of_nonzero (g : Guide E) (a : g.vec i k ≠ 0) : g.point k = g.point i := by
  by_cases u : k = i
  · rw [u]
  by_cases b : E.full (R.ofAxis i)
  · by_cases t : k = g.point i
    · rw [t];exact g.pin_eq b
    exact (a (by simp [Guide.vec,Skew.axis,u,t])).elim
  exact (a (by simp [g.trivial_vec b,Skew.axis,u])).elim

include v read₀ closed₀

theorem frozen_apart (a : w.guide.point j ≠ w.guide.point i) :
    Apart w.parts.ofAxis (v.guide.vec j) (Skew.axis F i) := by
  intro l k r b e
  have t : k = i := by by_contra z;exact b (by simp [Skew.axis,z])
  subst k
  have o := point_of_nonzero v.guide r
  simp only [w.still_point v closed₀ read₀] at o
  exact a (o.symm.trans (w.same_cluster.mp e))

theorem frozen_entry (r : w.guide.active j) (b : w.guide.velocity i = 1)
    (a : w.guide.point j ≠ w.guide.point i) :
    v.previous j i = w.previous j i := by
  have h := w.inherit_rank (w.frozen_apart v closed₀ read₀ a)
    (w.frozen_axis v closed₀ read₀ r) b
  rw [w.still_axis closed₀] at h
  rw [previous,Guide.outside,of_apply,w.still_point v closed₀ read₀,
    w.still_point v closed₀ read₀,ite_eq_left a,
    (Skew.Hubs.Delayed.passive_data ((w.still_rate v read₀ i).trans b)).2.2.2]
  exact h

end

/-! Transport a valid order using precisely the same source or earlier active parent for each ranked part. -/
section

include w

include v read₀ closed₀

theorem frozen_rank (s : Ranked w.guide ρ) : Ranked v.guide ρ := by
  intro i b
  obtain ⟨j,m,y,c,t,l,z,u⟩ := s i ((w.still_active v read₀ i).mp b)
  have p : v.guide.point j = v.guide.point i := by
    rw [w.still_point v closed₀ read₀,w.still_point v closed₀ read₀,c]
  have r : ∀ k, v.guide.active k → v.guide.point k = v.guide.point i → m ≤ ρ k := by
    intro k a e
    apply l k ((w.still_active v read₀ k).mp a)
    rwa [w.still_point v closed₀ read₀,w.still_point v closed₀ read₀] at e
  have q := (w.still_rate v read₀ j).trans t
  rcases z with rfl|⟨k,a,h,rfl⟩
  · exact ⟨j,m,v.oldRow,p,q,r,.inl rfl,by rw [w.frozen_source v closed₀ read₀ t];exact u⟩
  have e : w.guide.point k ≠ w.guide.point j := fun d => h.not_ge (l k a (d.trans c))
  exact ⟨j,m,v.previous k,p,q,r,.inr ⟨k,(w.still_active v read₀ k).mpr a,h,rfl⟩,
    by rw [w.frozen_entry v closed₀ read₀ a t e];exact u⟩

end

/-! A part first occurs at the same index in the inherited order. Membership is compared via the physical pin. -/
section

include w

include v read₀ closed₀

theorem frozen_cluster (i j : Fin n) :
    v.parts.ofAxis i = v.parts.ofAxis j ↔ w.parts.ofAxis i = w.parts.ofAxis j := by
  rw [v.same_cluster,w.same_cluster,w.still_point v closed₀ read₀,w.still_point v closed₀ read₀]

theorem frozen_group :
    v.parts.ofAxis i ∈ Wedge.Ladder.groups v.parts v.guide.active ρ N ↔
    w.parts.ofAxis i ∈ Wedge.Ladder.groups w.parts w.guide.active ρ N := by
  constructor
  · rintro ⟨j,b,t,c⟩
    exact ⟨j,(w.still_active v read₀ j).mp b,t,(w.frozen_cluster v closed₀ read₀ _ _).mp c⟩
  rintro ⟨j,b,t,c⟩
  exact ⟨j,(w.still_active v read₀ j).mpr b,t,(w.frozen_cluster v closed₀ read₀ _ _).mpr c⟩

theorem frozen_before (a : v.BeforePart ρ N i) : w.BeforePart ρ N i :=
  fun z => a ((w.frozen_group v closed₀ read₀).mpr z)

end

/-! The first nonzero entry and every earlier zero survive. This also reflects a new hit back to the original scan. -/
section

include w

include v read₀ closed₀

theorem prior_entry (p : w.BeforePart ρ N i) (e : w.guide.velocity i = 1)
    (r : w.guide.active j) (b : ρ j < N) :
    v.previous j i = w.previous j i :=
  w.frozen_entry v closed₀ read₀ r e (fun c => p ⟨j,r,b,w.same_cluster.mpr c⟩)

theorem prior_parent {k₀ : ℕ} (p : w.BeforePart ρ N i) (e : w.guide.velocity i = 1)
    (h : w.ParentCode ρ N i k₀) : v.ParentCode ρ N i k₀ := by
  unfold ParentCode
  rw [w.frozen_source v closed₀ read₀ e]
  rcases h with a|⟨u,j,b,m,c,g,l⟩
  · exact .inl a
  refine .inr ⟨u,j,(w.still_active v read₀ j).mpr b,m,c,?_,?_⟩
  · rwa [w.prior_entry v closed₀ read₀ p e b m]
  intro k a t
  have q := (w.still_active v read₀ k).mp a
  rw [w.prior_entry v closed₀ read₀ p e q (t.trans m)]
  exact l k q t

theorem prior_hit (p : w.BeforePart ρ N i) (e : w.guide.velocity i = 1)
    (h : v.formerHit ρ N i) : w.formerHit ρ N i := by
  rcases h with a|⟨j,b,m,c⟩
  · exact .inl (by rwa [w.frozen_source v closed₀ read₀ e] at a)
  have r := (w.still_active v read₀ j).mp b
  exact .inr ⟨j,r,m,by rwa [w.prior_entry v closed₀ read₀ p e r m] at c⟩

end

/-! Rank and parent arrays need no writes between successful refreshes. Only the guide image is refreshed. -/
section

include w

variable {base : Mem ℕ}
include v read₀ closed₀

theorem frozen_memo {r : Mem ℕ} (s : w.Memorized ρ base r) : v.Memorized ρ base r := by
  constructor
  · intro i N b c t u
    have y := w.frozen_before v closed₀ read₀ b
    have l := (w.still_rate v read₀ _).symm.trans t
    exact w.prior_parent v closed₀ read₀ y l
      (s.saved i N y ((w.frozen_group v closed₀ read₀).mp c) l u)
  intro i N b c t u
  have y := w.frozen_before v closed₀ read₀ b
  have l := (w.still_rate v read₀ _).symm.trans t
  obtain ⟨j,a,r,m,k⟩ := s.largest i N y ((w.frozen_group v closed₀ read₀).mp c) l
    (w.prior_hit v closed₀ read₀ y l u)
  exact ⟨j,(w.frozen_cluster v closed₀ read₀ _ _).mpr a,(w.still_rate v read₀ j).trans r,m,k⟩

end

/-! Skips cannot create any extra credit for future dense scans. The same potential thus accounts for any mixture of both kinds of step. -/
section

include w

include v
theorem light_mono : v.lightFund ≤ w.lightFund := by
  have q := w.light_budget v (Y₁:=fun _ => false) (by intro _ t;contradiction) 0
  exact (Nat.le_add_left _ _).trans q

theorem cool_mono : v.coolCost ≤ w.coolCost := by
  unfold coolCost fanWork
  apply sum_le_sum_of_subset
  intro i a
  exact mem_filter.mpr ⟨mem_univ _,mt (w.grows v i) (mem_filter.mp a).2⟩

include read₀ closed₀

theorem held_skipped (ρ : Fin n → ℕ) : v.heldCount ρ ≤ w.heldCount ρ := by
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro j e
  obtain ⟨b,r,t,k,u,c,d⟩ := (mem_filter.mp e).2
  exact mem_filter.mpr ⟨mem_univ _,b,(w.still_active v read₀ _).mp r,
    mt (w.grows v j) t,k,(w.still_active v read₀ _).mp u,
    (w.frozen_cluster v closed₀ read₀ _ _).mp c,d⟩

end

end Look

end NR53.Front
