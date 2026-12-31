import NR53.InitLabPeriodMotorHold
import NR53.RivalStage

/-! A completed answer either starts a genuinely positive new width or certifies a band exit. -/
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

section

include z

theorem Landing.accept (v : b.2.1 = true) (p₀ : sig.2.2 = false)
    (f : chargesAt (s.next b) p = markedCost c W.marks) (full : Completed A K ∅)
    (r : 0 < u) (y : s.permit b u = true) :
    ∃ j, 0 < j ∧ Position A c u (s.next b) W j := by
  obtain ⟨a,l,_⟩ := z.outcome.finished v p₀
  obtain ⟨large,G,fees,i,g⟩ := (z.trial.post.mpr v).accept
    (z.trial.flags.retry.trans p₀) ((next_charges s b p).symm.trans f) l z.live a full r y
  exact g.beginning (z.fresh v p₀).2 large z.small

theorem Landing.reject (v : b.2.1 = true) (full : Completed A K ∅)
    (r : 0 < u) (y : s.permit b u = false) :
    sig.2.2 = false ∧ W.Ready A c ∧ Header (s.next b) W ∧
      (W.live.card < u^5 ∨ ∃ G : Locations d h (sitesAt (s.next b) h),
        ForSet d (dataAt (s.next b) h) W.live G ∧ (G.nodes W.live).special W.live.card) := by
  have e : b.2.2.1 = false := Bool.eq_false_iff.mpr
    (fun e => Bool.noConfusion (y.symm.trans (State.permit_iff.mpr (Or.inl e))))
  have q := z.trial.flags.retry.symm.trans e
  obtain ⟨a,l,_⟩ := z.outcome.finished v q
  exact ⟨q,a,l,((z.trial.post.mpr v).reject l z.live a full r y).2⟩

end

/-! While the period continues, issue a new movement or a zero-width retry and derive the adjacent progress estimate. -/
section

include z

theorem Landing.follow (v : b.2.1 = true) (g : sig.2.1 = false)
    (full : Completed A K ∅) (r : 0 < u) (y : s.permit b u = true) :
    ∃ j, Position A c u (s.next b) W j ∧ (j = 0 ↔ sig.2.2 = true) := by
  cases t : sig.2.2 with
  | true => exact ⟨0,z.retry t (z.unchanged g),by simp⟩
  | false =>
    obtain ⟨j,h,m⟩ := z.accept v t (z.unchanged g) full r y
    exact ⟨j,m,by simp [h.ne']⟩

theorem Landing.forward (v : b.2.1 = true) (p₀ : sig.2.2 = false)
    (g : Position A c u (s.next b) W j) : 0 < j :=
  g.course.mode.1.mp (z.fresh v p₀).1

end

end

/-! The support of positive cuts determines the ownership and ancestor tests. -/
section

structure SameTree (x y : TreeData) : Prop where
  size : x.1 = y.1
  side : x.2.2.1 = y.2.2.1
  positive : ∀ i < x.1, 0 < x.2.2.2 i ↔ 0 < y.2.2.2 i

theorem same_enumeration {f g : Mem Bool}
    (a : ∀ j < i, f j = g j) : enumerate f i = enumerate g i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e := ih (fun j h => a j (Nat.lt_succ_of_lt h))
    simp only [enumerate,scan] at e ⊢
    rw [a i (Nat.lt_succ_self i),e]

variable {x y : TreeData} (g : SameTree x y)
include g

theorem SameTree.edges_eq : edges x = edges y := by
  rw [edges,edges,← g.size]
  exact same_enumeration (fun i h => decide_eq_decide.mpr (g.positive i h))

theorem SameTree.inside_eq : inside x = inside y := by
  funext k i
  rw [inside,inside,Forest.count,Forest.count,g.edges_eq,g.side]

theorem SameTree.owner_eq (m : ℕ) : owner m x = owner m y := by
  simp only [owner,Forest.count,Forest.sizes,g.inside_eq,g.edges_eq]

theorem SameTree.ancestor_eq (m : ℕ) : ancestor m x = ancestor m y := by
  funext k l
  have a : Forest.sizes m x = Forest.sizes m y := by
    simp only [Forest.sizes,Forest.count,g.inside_eq,g.edges_eq]
  have b : sample m x = sample m y := by
    simp only [sample,Forest.count,g.inside_eq,g.edges_eq]
  rw [ancestor,ancestor,a,b,g.inside_eq]

end

/-! The same cut indicators and positivity pattern determine rule three independently of all prices. -/
section
variable {x y : TreeData} (g : SameTree x y)

include g

theorem SameTree.incident_eq (m : ℕ) : Forest.incident m x = Forest.incident m y := by
  have p : parent m x = parent m y := by
    simp only [parent,Forest.sizes,Forest.count,g.inside_eq,g.edges_eq,g.ancestor_eq]
  funext k i
  have c : Forest.count x = Forest.count y := by rw [Forest.count,Forest.count,g.edges_eq]
  have t : Forest.inv x = Forest.inv y := by rw [Forest.inv,Forest.inv,c,g.edges_eq]
  rw [Forest.incident,Forest.incident,p,c,← g.size,t,grid,grid,tab,tab]
  by_cases u : k < Forest.count y + 1
  · rw [ite_eq_left u,ite_eq_left u]
    by_cases a : i < x.1
    · rw [tab_in _ _ a,tab_in _ _ a,decide_eq_decide.mpr (g.positive i a)]
    simp only [tab,a,ite_false]
  simp only [u,ite_false]

theorem SameTree.graph_eq (m : ℕ) : graph m x = graph m y := by
  have p : Forest.paint m x = Forest.paint m y := by
    have eq : Forest.above m x = Forest.above m y := by
      simp only [Forest.above,Forest.count,g.edges_eq,g.ancestor_eq]
    have c : Forest.count x = Forest.count y := by rw [Forest.count,Forest.count,g.edges_eq]
    rw [Forest.paint,Forest.paint,c,eq]
  rw [graph,graph,g.owner_eq,g.incident_eq,p,Forest.count,Forest.count,g.edges_eq]

theorem SameTree.rule (m p : ℕ) (a b : Mem ℤ) (w : Mem Bool) :
    separate (request m p a x w) = separate (request m p b y w) := by
  change (rules (graph m x) m x.1 w).1 = (rules (graph m y) m y.1 w).1
  rw [g.graph_eq,g.size]

end

/-! No positive tree edge can vanish before the first endpoint. -/
section
variable (r : WidthFrame s A c X G f k)

include r

theorem WidthFrame.support (J : Selection p) :
    (Stock.Meter.point G X J s.elapsed).dual.live = X.dual.live := by
  refine Finset.Subset.antisymm (Locations.moved_live G X.dual _) ?_
  intro i hi
  apply Prices.mem_live.mpr
  by_contra! t
  have a := r.before.trans_le r.cap
  rw [r.toHeader.request_eq] at a
  apply a.ne
  apply exact_edge r.graph r.live a.le
  rw [r.dual]
  exact ⟨i,Prices.mem_live.mp hi,Nat.eq_zero_of_le_zero t⟩

theorem WidthFrame.nowReady (q : (Stock.Meter.point G X J s.elapsed).Prepared A c) :
    (Stock.Meter.point G X J s.elapsed).Ready A c := by
  refine ⟨q,?_,?_,r.common.interior (r.min.lower r.before) q.valid⟩
  · rw [r.support J]
    exact r.common.ready.exactCount
  intro i hi j hj t
  rw [r.support J] at hi hj
  exact r.common.ready.simple i hi j hj t

end

/-! Restart a width at its current tree without paying for any intervening exchange. -/
def State.reconsider (s : State) (a : Mem ℤ) : State :=
  (request s.rows s.pairs a (s.current s.elapsed) s.live,0,s.moving)

theorem State.current_side (s : State) (i : ℕ) :
    (s.current i).2.2.1 = s.tree.2.2.1 := by
  unfold State.current
  split <;> rfl

theorem WidthFrame.same_tree (r : WidthFrame s A c X G f k) :
    SameTree (dataAt s h) (h,(s.current s.elapsed).2) := by
  refine ⟨rfl,(s.current_side _).symm,?_⟩
  intro i hi
  let l : Fin h := ⟨i,hi⟩
  have e : X.dual.live = (dualAt s d h s.elapsed).live := by
    rw [r.holds r.before.le X.chosen,r.support]
  have q := Finset.ext_iff.mp e l
  rw [Prices.mem_live,Prices.mem_live,← r.dual] at q
  exact q

theorem Course.inspect (r : Course A c s Y w) (a : Mem ℤ) : Header (s.reconsider a) Y := by
  obtain ⟨d,p,h⟩ := r.dimensions
  refine ⟨d,p,(s.current_count _).trans h,?_,?_⟩
  · cases r with
    | retry t => exact t.live
    | width _ t => exact t.live
  have k := r.start
  rw [path,Nat.add_zero] at k
  exact k

/-! At an interior point the support and rule-three decision are unchanged. -/
theorem Course.regular (r : Course A c s Y w) (a : Mem ℤ) (m : s.moving = true) :
    separate (s.reconsider a).1 = false := by
  have b := (r.inspect a).request_eq
  rw [b]
  change separate (request d p a (h,(s.current s.elapsed).2) s.live) = false
  cases r with
  | retry z => exact Bool.noConfusion (m.symm.trans z.retry)
  | @width X G f k J z =>
    rw [← z.same_tree.rule d p s.fees a s.live,← z.toHeader.request_eq]
    apply Bool.eq_false_iff.mpr
    exact mt (z.toHeader.separate_iff z.graph).mp z.common.regular

theorem Course.ready (r : Course A c s Y w) (q : Y.Prepared A c) (m : s.moving = true) :
    Y.Ready A c := by
  cases r with
  | retry z => exact Bool.noConfusion (m.symm.trans z.retry)
  | width J z => exact z.nowReady q

theorem marked_prepared (q : Y.Prepared A c) (v : Observe Y.chosen Y.marks Z) :
    ({Y with marks := Z} : Snapshot d p h).Prepared A c :=
  ⟨q.valid.observe v,q.coherent,q.nested,q.enough⟩

theorem marked_ready (q : Y.Ready A c) (v : Observe Y.chosen Y.marks Z) :
    ({Y with marks := Z} : Snapshot d p h).Ready A c :=
  ⟨marked_prepared q.toPrepared v,q.exactCount,q.simple,q.exhausted.observe q.valid v⟩

/-! Updating the marks at an entry permits a fresh width or the same immediate retry. -/
theorem Position.observe (r : Position A c u s Y w) (full : Completed A K ∅)
    (v : Observe Y.chosen Y.marks Z) (a : Mem ℤ)
    (f : ∀ i : Fin p, a i.val = markedCost c Z i) :
    ∃ j, Position A c u (s.reconsider a) {Y with marks := Z} j := by
  have b : Header (s.reconsider a) {Y with marks := Z} :=
    (r.course.inspect a).unchanged rfl rfl
  have e : chargesAt (s.reconsider a) p = markedCost c Z := funext f
  cases m : s.moving with
  | false =>
    have y : Waiting (s.reconsider a) {Y with marks := Z} := ⟨b,m,rfl⟩
    exact ⟨0,y.position (marked_prepared r.prepared v) e r.positive r.small⟩
  | true =>
    have y := marked_ready (r.course.ready r.prepared m) v
    obtain ⟨G,f,k,q⟩ := b.launch e y full r.positive m rfl (r.course.regular a m)
    obtain ⟨j,_,l⟩ := q.beginning rfl (r.large m) r.small
    exact ⟨j,l⟩

theorem Position.seen (r : Position A c u s Y w) (full : Completed A K ∅)
    (a : Mem ℤ)
    (f : ∀ i : Fin p, a i.val = markedCost c (Restarting.seen Y E τ).marks i) :
    ∃ j, Position A c u (s.reconsider a) (Restarting.seen Y E τ) j := by
  have v : Observe Y.chosen Y.marks (Restarting.seen Y E τ).marks := by
    simp only [Restarting.seen,Interval.repair]
    split
    · exact observe_align _ _ _
    simp [Observe]
  exact r.observe full v a f

end Motor
end Bound

end NR53.Branched.Rescan.Period
