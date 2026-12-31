import NR53.InitLabPeriodMotorRoute

/-! At a chosen site the price rises by one. The numerical prefix pays for each tested clock tick. -/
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

theorem Course.plus (r : Course A c s Y w) (v : i < w) (j : Fin d) :
    (path s d h (i+1)).price j = (path s d h i).price j +
      if j ∈ chosenSites s d then 1 else 0 := by
  cases r with
  | retry _ => omega
  | @width X G f k J p =>
    have a : s.elapsed+(i+1) ≤ f k := by omega
    have b : s.elapsed+i ≤ f k := by omega
    rw [path,path,p.holds a J,p.holds b J]
    simp only [Stock.Meter.point,Locations.moved,Locations.move,Locations.width,
      chosenSites,Substitute.Pool.chosen_iff,p.active]
    split <;> omega

theorem Course.segment (r : Course A c s Y w) (g : Y.Prepared A c) (v : i ≤ w) :
    (number s Y i).Prepared A c ∧
      ∃ b₀, Prefix A c Y (number s Y i) b₀ ∧ b₀.area = Y.live.card*i := by
  cases r with
  | retry a =>
    rw [Nat.eq_zero_of_le_zero v,(Course.retry (A:=A) (c:=c) a).zero]
    exact ⟨g,_,Prefix.start g.valid,by simp [NR53.Counts.zero]⟩
  | width J a =>
    rw [a.number J v]
    obtain ⟨p,h⟩ := a.step v g.valid
    exact ⟨p,_,h,rfl⟩

theorem Position.segment (r : Position A c u s Y w) (v : i ≤ w) :
    (number s Y i).Prepared A c ∧
      ∃ b₀, Prefix A c Y (number s Y i) b₀ ∧ b₀.area = Y.live.card*i ∧ u^5*i ≤ b₀.area := by
  obtain ⟨p,b,q,d⟩ := r.course.segment r.prepared v
  refine ⟨p,b,q,d,?_⟩
  rw [d]
  rcases Nat.eq_zero_or_pos i with h|h
  · simp [h]
  exact Nat.mul_le_mul_right _ (r.large (r.course.mode.1.mpr (h.trans_le v)))

/-! The first contact occurs at a tight pair or at the exhaustion of the public edge clock. -/
theorem Course.inside (r : Course A c s Y w) (z : Y.Prepared A c)
    (v : i < w) :
    Exhausted A (markedCost c Y.marks) (path s d h i) Y.chosen Y.live := by
  cases r with
  | retry _ => omega
  | width J a =>
    have p := (a.step v.le z.valid).1.valid
    have l := a.earlier v p
    have y := congrArg Snapshot.dual (a.number J v.le)
    change path s d h i = _ at y
    rw [y]
    exact l

theorem Course.finish (r : Course A c s Y w) (z : Y.Prepared A c)
    (v : Exhausted A (markedCost c Y.marks) (path s d h w) Y.chosen Y.live) :
    w = s.cutoff := by
  cases r with
  | retry y => exact y.zero.symm
  | @width X G f k J a =>
    have p := (a.step (i:=f k-s.elapsed) le_rfl z.valid).1.valid
    rw [a.amount] at p
    rw [path,a.amount,a.holds le_rfl J] at v
    exact a.last p v

theorem Position.elapse (r : Position A c u s Y w) (v : i ≤ w) :
    Feasible A (markedCost c Y.marks) (path s d h i) Y.chosen Y.live :=
  (r.segment v).1.valid

/-! Numerical assumptions for the physical price walk at any common movement or retry. -/
structure Travel (A : Mat F d p) (c : Fin p → ℤ) (Y : Snapshot d p h)
    (s : State) (w : ℕ) : Prop where
  start : path s d h 0 = Y.dual
  dec : ∀ i : ↥Y.live, s.feesAt i.val.val = if i.val ∈ chosenSites s d then 0 else 1
  plus : ∀ i < w, ∀ j : ↥Y.live,
    (path s d h (i+1)).price j.val = (path s d h i).price j.val +
      if j.val ∈ chosenSites s d then 1 else 0
  feas : ∀ i ≤ w, Feasible A (markedCost c Y.marks) (path s d h i) Y.chosen Y.live
  inside : ∀ i, 0 < i → i < w →
    Exhausted A (markedCost c Y.marks) (path s d h i) Y.chosen Y.live
  finish : 0 < w →
    Exhausted A (markedCost c Y.marks) (path s d h w) Y.chosen Y.live → w = s.cutoff
  le : w ≤ s.cutoff
  zero : w = 0 → s.cutoff = 0

theorem Position.travel (r : Position A c u s Y w) : Travel A c Y s w :=
  ⟨r.course.start,fun i => r.course.assignment i.val,
    fun _ h j => r.course.plus h j.val,fun _ h => r.elapse h,
    fun _ _ h => r.course.inside r.prepared h,fun _ => r.course.finish r.prepared,
    r.course.bound,r.course.reset⟩

/-! A trial accepts the restored basis via its certified numerical receipt and retains the original search flags. -/
section
open Stock NR53.Interval
variable {W : Snapshot d p h} {q B : NR53.Counts} {τ : ℕ}

section

structure Feedback (w : ℕ) (b : Reply) (sig : Ticket) (T : Selection d) : Prop where
  bound : b.1 ≤ w
  arrived : b.2.1 = true ↔ b.1 = w
  retry : b.2.2.1 = sig.2.2
  live : ∀ i : Fin d, b.2.2.2 i.val = true ↔ i ∈ T

structure Trial (A : Mat F d p) (c : Fin p → ℤ) (u : ℕ) (s : State)
    (Y : Snapshot d p h) (w : ℕ) (b : Reply) (sig : Ticket)
    (R : Selection p) (T : Selection d) (E : Selection p) : Prop where
  position : Position A c u s Y w
  flags : Feedback w b sig T
  search : ∃ κ t z J, SearchStep κ u t A (markedCost c Y.marks)
    (path s d h b.1) Y.marks E Y.chosen Y.live J T z sig
  posted : Posted A c (number s Y b.1) R T E u sig

def endView (s : State) (Y : Snapshot d p h) (b : Reply)
    (R : Selection p) (T : Selection d) (E : Selection p) (u : ℕ) :=
  returned (number s Y b.1) R T E u

variable (z : Trial A c u s Y w b sig R T E)
include z

theorem Trial.prepared :
    (endView s Y b R T E u).Prepared A c :=
  z.posted.prepared (z.position.segment z.flags.bound).1

theorem Trial.sub : T ⊆ Y.live := z.posted.history.account.sub

theorem Trial.small : T.card ≤ u^8 := (card_le_card z.sub).trans z.position.small

theorem Trial.post :
    AtArrival s b (endView s Y b R T E u) ↔ b.2.1 = true := by
  obtain ⟨d,p,h⟩ := z.position.course.dimensions
  exact ⟨fun r => r.arrived,fun q => ⟨d,p,h,z.flags.live,rfl,q⟩⟩

end

/-! Account for each tested displacement and prove that early suspension leaves the live set unchanged. -/
section
variable (z : Trial A c u s Y w b sig R T E)

include z

theorem Trial.price :
    ∃ q, Prefix A c Y (endView s Y b R T E u) q ∧ Y.live.card*b.1 ≤ q.area ∧
      u^5*b.1 ≤ q.area ∧ surcharge sig*u^8 ≤ coins q := by
  obtain ⟨_,k,p,a,d⟩ := z.position.segment z.flags.bound
  have v := z.posted.credit
  refine ⟨_,concat p z.posted.history,?_,?_,?_⟩
  · simp only [NR53.Counts.append]
    omega
  · simp only [NR53.Counts.append]
    omega
  simp only [NR53.Counts.append,coins] at v ⊢
  omega

theorem Trial.retry_live (v : sig.2.2 = true) :
    T.card < Y.live.card ∧ 0 < T.card := by
  obtain ⟨κ,t,v₀,J,r⟩ := z.search
  have q := r.flags.retry.mp v
  exact ⟨q.1,q.2.2.2.2⟩

theorem Trial.interrupted (v : b.2.1 = false) :
    b.1 < w ∧ T = Y.live ∧ sig.2.1 = false ∧ sig.2.2 = false := by
  have t := lt_of_le_of_ne z.flags.bound (mt z.flags.arrived.mpr (Bool.eq_false_iff.mp v))
  obtain ⟨κ,k,v₀,J,r⟩ := z.search
  have y : T = Y.live := z.position.course.inside z.position.prepared t _ _ r.out
  have l : ¬T.card < Y.live.card := by rw [y]; exact lt_irrefl _
  exact ⟨t,y,Bool.eq_false_iff.mpr (fun p => l (r.flags.watch.mp p).1),
    Bool.eq_false_iff.mpr (fun p => l (r.flags.retry.mp p).1)⟩

end

/-! Restore any equivalent basis at an interrupted clock and retain the original request. -/
theorem Course.shorter (v : Course A c s Y w) (t : i < w) (R : Selection p) :
    Course A c (s.suspend i) {number s Y i with chosen := R} (w-i) := by
  cases v with
  | retry _ => omega
  | @width X G f k J p =>
    rw [p.number J t.le,Nat.sub_sub]
    exact Course.width R (p.pause (by omega))

theorem Trial.still (z : Trial A c u s Y w b sig R T E)
    (v : b.2.1 = false) :
    Position A c u (s.next b) (endView s Y b R T E u) (w-b.1) := by
  obtain ⟨t,y,q,_⟩ := z.interrupted v
  have l : endView s Y b R T E u = {number s Y b.1 with chosen := R} := by
    rw [endView,(z.posted.no_watch q).1,y]
    rfl
  refine ⟨z.prepared,?_,?_,z.small,?_,?_⟩
  · rw [next_charges,l]
    exact z.position.fees
  · rw [l]; exact z.position.positive
  · rw [l,State.suspended v]
    exact z.position.large
  rw [l,State.suspended v]
  exact z.position.course.shorter t R

/-! An entire common width pays for a stage despite a change of basis en route. -/
theorem Course.fewer (r : Course A c s Y w) (m : s.moving = true)
    (a : Y.Prepared A c) (sub : W.live ⊆ Y.live)
    (nodes : W.vertices ≤ (path s d h w).live.card+1)
    (done : W.live = Y.live → Exhausted A (markedCost c Y.marks)
      (path s d h w) Y.chosen Y.live) : W.todo < Y.todo := by
  cases r with
  | retry p => exact Bool.noConfusion (m.symm.trans p.retry)
  | @width X G f k J p =>
    have z := (p.step (i:=f k-s.elapsed) le_rfl a.valid).1.valid
    rw [p.amount] at z
    rw [path,p.amount,p.holds le_rfl J] at nodes done
    refine p.common.finished p.site p.min sub nodes ?_
    intro q
    exact p.common.old_done (J:=J) p.min z (done q)

theorem Course.active_gain (r : Course A c s Y w) (m : s.moving = true)
    (y : s.elapsed = 0) (full : Completed A K ∅)
    (cost : Y.live.card*w ≤ q.area) (d : W.todo < Y.todo) :
    Progress u Y W q 1 := by
  cases r with
  | retry p => exact Bool.noConfusion (m.symm.trans p.retry)
  | @width X G f k J p =>
    rw [y,Nat.sub_zero] at cost
    exact p.common.progress p.site full cost d

/-! Retries keep the arrival prices. A completed nonretry call also simplifies the tree. -/
structure EndState (A : Mat F d p) (c : Fin p → ℤ) (s : State) (b : Reply)
    (sig : Ticket) (U W : Snapshot d p h) : Prop where
  follow : Prefix A c U W NR53.Counts.zero
  same : W.chosen = U.chosen ∧ W.live = U.live ∧ W.marks = U.marks
  waiting : sig.2.2 = true → Waiting (s.next b) W
  kept : sig.2.2 = true → W = U
  short : b.2.1 = false → W = U
  finished : b.2.1 = true → sig.2.2 = false →
    W.Ready A c ∧ Header (s.next b) W ∧ W.vertices ≤ U.dual.live.card+1

theorem Trial.output (z : Trial A c u s Y w b sig R T E) :
    ∃ W, EndState A c s b sig (endView s Y b R T E u) W := by
  let U := endView s Y b R T E u
  have ok : U.valid A c := z.prepared.valid
  cases v : b.2.1 with
  | false =>
    have k := (z.interrupted v).2.2.2
    exact ⟨U,.start ok,⟨rfl,rfl,rfl⟩,by simp [k],fun _ => rfl,fun _ => rfl,by simp [v]⟩
  | true =>
    have a := z.post.mpr v
    cases q : sig.2.2 with
    | true =>
      exact ⟨U,.start ok,⟨rfl,rfl,rfl⟩,fun _ => a.retry (z.flags.retry.trans q),
        fun _ => rfl,fun _ => rfl,by simp [q]⟩
    | false =>
      obtain ⟨ρ,p,t,l,m⟩ := a.settled (z.flags.retry.trans q) z.prepared (z.posted.clear q)
      exact ⟨_,t,⟨rfl,rfl,rfl⟩,by simp [q],by simp [q],by simp [v],fun _ _ => ⟨p,l,m⟩⟩

/-! A full displacement decreases the stage potential, including the case of an unfinished retry chain. -/
theorem Trial.decreases (z : Trial A c u s Y w b sig R T E)
    (f₀ : EndState A c s b sig (endView s Y b R T E u) W)
    (v : b.2.1 = true) (m : s.moving = true) : W.todo < Y.todo := by
  have l : W.live = T := f₀.same.2.1
  have sub : W.live ⊆ Y.live := l.symm ▸ z.sub
  cases retry : sig.2.2 with
  | true =>
    have q := nonincreasing f₀.follow
    change W.todo ≤ Y.vertices + T.card at q
    exact lt_of_le_of_lt q (Nat.add_lt_add_left (z.retry_live retry).1 Y.vertices)
  | false =>
    have p := (f₀.finished v retry).2.2
    change W.vertices ≤ (path s d h b.1).live.card+1 at p
    rw [z.flags.arrived.mp v] at p
    refine z.position.course.fewer m z.position.prepared sub p ?_
    intro q
    rw [← z.flags.arrived.mp v]
    obtain ⟨κ,t,x,J,r⟩ := z.search
    exact exhausted_on_idle r (by rw [← l,q];exact lt_irrefl _)

structure Landing (A : Mat F d p) (c : Fin p → ℤ) (u : ℕ) (s : State)
    (Y : Snapshot d p h) (w : ℕ) (b : Reply) (sig : Ticket)
    (R : Selection p) (T : Selection d) (E : Selection p)
    (W : Snapshot d p h) (q : NR53.Counts) : Prop where
  trial : Trial A c u s Y w b sig R T E
  outcome : EndState A c s b sig (endView s Y b R T E u) W
  history : Prefix A c Y W q
  area : u^5*b.1 ≤ q.area
  credit : Stock.surcharge sig*u^8 ≤ coins q
  progress : s.moving = true → s.elapsed = 0 → b.2.1 = true → Progress u Y W q 1

/-! Attach movement, observation and stage credit to the same restored snapshot. -/
section

theorem Trial.close (z : Trial A c u s Y w b sig R T E)
    (full : Completed A K ∅) :
    ∃ W q, Landing A c u s Y w b sig R T E W q := by
  obtain ⟨W,g⟩ := z.output
  obtain ⟨q,v,a,t,l⟩ := z.price
  have m : Prefix A c Y W q := by
    simpa only [NR53.Counts.zero,NR53.Counts.append,add_zero] using concat v g.follow
  refine ⟨W,q,z,g,m,t,l,?_⟩
  intro run y p
  rw [z.flags.arrived.mp p] at a
  exact z.position.course.active_gain run y full a (z.decreases g p run)

variable (z : Landing A c u s Y w b sig R T E W q)
include z

theorem Landing.chosen : W.chosen = R := z.outcome.same.1
theorem Landing.live : W.live = T := z.outcome.same.2.1

theorem Landing.mark :
    W.marks = if sig.2.1 then align R Y.marks E else Y.marks :=
  z.outcome.same.2.2.trans z.trial.posted.mark

theorem Landing.small : W.live.card ≤ u^8 := by rw [z.live]; exact z.trial.small

theorem Landing.fixed (a : sig.2.2 = true) : W.dual = path s d h b.1 :=
  congrArg Snapshot.dual (z.outcome.kept a)

theorem Landing.unchanged (h : sig.2.1 = false) :
    chargesAt (s.next b) p = markedCost c W.marks := by
  rw [next_charges,z.mark,ite_eq_right (Bool.eq_false_iff.mp h)]
  exact z.trial.position.fees

end

/-! Reissue the numerical position after a fresh selection or a retry. -/
theorem WidthFrame.beginning (a : WidthFrame s A c X G f k)
    (e : s.elapsed = 0) (l : u^5 ≤ X.live.card) (m : X.live.card ≤ u^8) :
    ∃ w, 0 < w ∧ Position A c u s X w := by
  have q := Course.width X.chosen a
  rw [e,Nat.sub_zero,point_zero] at q
  have r := a.common.ready
  exact ⟨_,a.common.width_positive a.site,
    r.toPrepared,a.fees,a.common.positive,m,fun _ => l,q⟩

theorem Waiting.position (a : Waiting s X) (h : X.Prepared A c)
    (g : chargesAt s p = markedCost c X.marks)
    (l : 0 < X.live.card) (m : X.live.card ≤ u^8) :
    Position A c u s X 0 :=
  ⟨h,g,l,m,(fun y => Bool.noConfusion (y.symm.trans a.retry)),.retry a⟩

end

end Motor
end Bound

end NR53.Branched.Rescan.Period
