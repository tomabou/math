import GMP.Panels.GlyphWoods
import GMP.Time.Search.Past
import UMP.HIWallHeight

/-! **Origin of physical units.** Retain a discovery certificate through
the actual labels of the HI search. In the support of a difference both
coordinates have the same predecessor. -/

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


/-- A remembered discovery of a physical coordinate. Lower contacts remain
absent as new labels are appended. -/
structure Discovered (c : Config V) (M : V → V → Bit) (s : State V Bit)
    (p : V → Physical.Code V) (u a : V) : Prop where
  seen : s.known u = true
  listed : s.labeled a = true
  height : c.height s (s.parent u) = c.height s a
  hit : value M (p a) (unit u) ≠ 0
  prior : ∀ z, s.labeled z = true → c.height s z < c.height s a →
    value M (p z) (unit u) = 0

/-- Every occurrence in a labeled row is later than the common predecessor.
Inside a cut its level plus that of the predecessor is affordable at birth. -/
structure Occurs (c : Config V) (s : State V Bit) (x a : V) : Prop where
  seen : s.known x = true
  height : c.height s (s.parent x) = c.height s a
  later : s.labeled x = true → c.height s a < c.height s x
  cost : ∀ H ∈ s.cuts, x ∈ H → c.height s x + c.height s a ≤ 2*s.tick H + 1

/-- On a nontrivial component of the substitution forest the owner
is the same labeled predecessor throughout the component. -/
structure Owners (c : Config V) (M : V → V → Bit) (s : State V Bit)
    (p : V → Physical.Code V) (O : V → Option V) : Prop where
  discovered : ∀ {u a}, O u = some a → Discovered c M s p u a
  occurs : ∀ {u a x}, O u = some a → Uses (p x) u → Occurs c s x a
  pending : ∀ {x}, Pending s x → ∃ u, p x = unit u ∧ O u = some (s.parent x)
  pair : ∀ {x u v}, p x = (some u,some v) → ∃ a, O u = some a ∧ O v = some a

omit [Fintype V] in
theorem empty (c : Config V) (M : V → V → Bit) :
    Owners c M (c.start M) unit (fun _ => none) := by
  refine ⟨by simp,by simp,?_,?_⟩
  · rintro z ⟨no,_⟩
    contradiction
  simp [unit]

omit [DecidableEq V] [Fintype V] in
theorem Owners.singleton (old : Owners c M s p O) (codes : Chart c M s p)
    (forest : Charted.Forest c p) (fresh : s.known u = false) (hit : Uses (p x) u) :
    x = u := by
  rcases hit with l|r
  · exact forest.unique l (congrArg Prod.fst (codes.unknown _ fresh))
  obtain ⟨v,head⟩ := Option.ne_none_iff_exists'.mp (forest.paired r).2
  obtain ⟨a,_,assigned⟩ := old.pair (x:=x) (Prod.ext head r)
  exact Bool.noConfusion (fresh.symm.trans (old.discovered assigned).seen)

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


omit [DecidableEq V] [Fintype V] in
theorem used_known (post : Chart c M t q) (seen : t.known u = true)
    (hit : Uses (q x) u) : t.known x = true := by
  cases e : t.known x with
  | true => rfl
  | false =>
    obtain rfl := uses_unit.mp ((post.unknown x e) ▸ hit : Uses (unit x) u)
    exact Bool.noConfusion (e.symm.trans seen)

/-- Common facts used by insertion and insertion-free steps.
The last bound is imposed only on a newly registered cut. -/
structure Advance (c : Config V) (M : V → V → Bit) (s t : State V Bit)
    (p q : V → Physical.Code V) (k : ℕ) : Prop where
  scan : Advances c M s t p q
  earlier : c.ParentStage s k
  stay : ∀ z, s.labeled z = true → c.height t z = c.height s z
  marked : ∀ z, s.known z = true → t.known z = true
  parents : ∀ z, s.known z = true → c.height t (t.parent z) = c.height s (s.parent z)
  live : ∀ z, t.labeled z = true → s.labeled z = false → q z ≠ nil → k < c.height t z
  dates : ∀ H ∈ t.cuts, ∀ z ∈ H, (s.labeled z = true ∧ H ∈ s.cuts ∧ t.tick H = s.tick H)
    ∨ c.height t z + c.height t (t.parent z) ≤ 2*t.tick H + 1

namespace Advance

omit [DecidableEq V] [Fintype V]

theorem carry (tr : Advance c M s t p q k) (old : Discovered c M s p u a) :
    Discovered c M t q u a := by
  refine ⟨tr.marked _ old.seen,tr.scan.mono _ old.listed,?_,?_,?_⟩
  · rw [tr.parents _ old.seen,old.height,tr.stay _ old.listed]
  · rw [tr.scan.fixed _ old.listed]
    exact old.hit
  intro z l small
  rw [tr.stay _ old.listed] at small
  cases e : s.labeled z with
  | true =>
    rw [tr.stay _ e] at small
    rw [tr.scan.fixed _ e]
    exact old.prior z e small
  | false =>
    have first := tr.earlier u old.seen
    rw [old.height] at first
    have zero := not_not.mp (mt (tr.live z l e) (small.trans_le first).not_gt)
    rw [zero,value_nil]

theorem occurrence (tr : Advance c M s t p q k) (new : Discovered c M t q u a)
    (hit : Uses (q x) u) (low : c.height t a ≤ k)
    (pos : c.height t (t.parent x) = c.height t a)
    (prior : s.labeled x = true → s.labeled a = true ∧ Occurs c s x a) :
    Occurs c t x a := by
  refine ⟨used_known tr.scan.chart new.seen hit,pos,?_,?_⟩
  · intro l
    cases e : s.labeled x with
    | true =>
      obtain ⟨la,old⟩ := prior e
      rw [tr.stay _ e,tr.stay _ la]
      exact old.later e
    | false =>
      have nz : q x ≠ nil := fun eq => uses_nil ((eq ▸ hit) : Uses nil u)
      exact low.trans_lt (tr.live x l e nz)
  intro H mh xh
  rcases tr.dates _ mh _ xh with ⟨l,was,eq⟩|born
  · obtain ⟨la,old⟩ := prior l
    rw [tr.stay _ l,tr.stay _ la,eq]
    exact old.cost _ was xh
  rwa [← pos]

theorem keep (tr : Advance c M s t p q k) (old : Owners c M s p O)
    (owned : O u = some a) (hit : Uses (q x) u)
    (pos : c.height t (t.parent x) = c.height t a) : Occurs c t x a := by
  have prev := old.discovered owned
  have step := tr.earlier _ prev.seen
  rw [prev.height,← tr.stay _ prev.listed] at step
  exact tr.occurrence (tr.carry prev) hit step pos fun l =>
    ⟨prev.listed,old.occurs owned (by rwa [← tr.scan.fixed _ l])⟩

theorem keep_at (tr : Advance c M s t p q k) (old : Owners c M s p O)
    (owned : O u = some a) (hit : Uses (p x) u) :
    c.height t (t.parent x) = c.height t a := by
  have row := old.occurs owned hit
  rw [tr.parents _ row.seen,row.height,tr.stay _ (old.discovered owned).listed]

end Advance

end GMP.Panels.Chronicle

namespace GMP.Panels.Chronicle

open GMP.Graphic GMP.Search GMP.Search.Physical
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix

variable {V : Type} [DecidableEq V] [Fintype V] {c : Config V}
  {s t : State V Bit} {k i j : ℕ} {x y z u v a b g : V}
  {M : V → V → Bit} {p q : V → Physical.Code V} {O O' : V → Option V}
  {d : Step2 V} {f : Fork V}


/-- The temporal information of a checked HI prefix. -/
structure HistoryAt (c : Config V) (M : V → V → Bit) (s : State V Bit) : Prop where
  bank : c.Bank
  init : c.StageData (c.start M)
  through : ∃ n, c.Changes c.ChartSource (c.start M) n s
  valid : c.ChartSource s

theorem HistoryAt.stage (data : HistoryAt c M s) : c.StageData s := by
  obtain ⟨_,tr⟩ := data.through
  exact data.init.trace data.bank tr

theorem HistoryAt.cover (data : HistoryAt c M s) {H} (mh : H ∈ s.cuts)
    (mz : z ∈ H) : s.labeled z = true := by
  obtain ⟨_,_,facts,_⟩ := data.stage.2.2
  exact facts.blocks.covered _ mh _ mz

theorem HistoryAt.local_table (data : HistoryAt c M s) : c.Local s :=
  data.bank.beforeChart.table s ⟨data.valid,data.valid.2.2.1.tracked.table⟩

theorem register_time (ctx : HistoryAt c M s) (post : c.Core t)
    {mask : V → Bool} (reg : s.Register t k mask b) (clock : c.ParentClock t k) :
    ∀ H ∈ t.cuts, ∀ z ∈ H, (s.labeled z = true ∧ H ∈ s.cuts ∧ t.tick H = s.tick H)
      ∨ c.height t z + c.height t (t.parent z) ≤ 2*t.tick H + 1 := by
  intro H mh z mz
  by_cases eq : H = cut mask b
  · subst H
    obtain ⟨inside,ne⟩ := State.in_cut.mp mz
    have known : t.known z = true := by
      apply Bool.eq_true_of_not_eq_false
      intro unknown
      exact ne (post.single _ unknown _ ((reg.rewrite reg.inside).trans (reg.rewrite inside).symm)).symm
    right
    simp only [reg.tick,ite_true]
    exact clock z known (reg.assign _ inside ne)
  rw [reg.cuts] at mh
  have old := (mem_insert.mp mh).resolve_left eq
  exact .inl ⟨ctx.cover old mz,old,by simp [reg.tick,eq]⟩

structure During (c : Config V) (s t : State V Bit) (k : ℕ) : Prop where
  prior : c.ParentStage s k
  new : c.ParentStage t k
  clock : c.ParentClock t k
  fresh : ∀ z, Pending s z → t.labeled z = true →
    c.height t z + c.height t (t.parent z) = 2*k+1

theorem HistoryAt.times (ctx : HistoryAt c M s) (scan : c.MergeScan s k x y)
    (same : c.merge s k x y = t) : During c s t k := by
  subst t
  obtain ⟨_,tr⟩ := ctx.through
  obtain ⟨clock,pre,post⟩ := ParentClock.before ctx.bank ctx.init tr scan.step
  obtain ⟨price,add⟩ := scan.clock ctx.bank clock pre post
  exact ⟨pre,post,price,add⟩

omit [DecidableEq V] [Fintype V] in
theorem During.late (when : During c s t k) (pend : Pending s z)
    (seen : t.known z = true) (l : t.labeled z = true) : k < c.height t z := by
  have v := when.new z seen
  have e := when.fresh z pend l
  omega

end GMP.Panels.Chronicle
