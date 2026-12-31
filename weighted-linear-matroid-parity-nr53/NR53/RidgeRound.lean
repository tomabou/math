import NR53.RoundCost
import UMP.HIFreezeProofInput

/-! The maximal cuts are exactly the nontrivial blocks whose
representative is auxiliary, with the representative itself removed. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
open UMP.HI UMP.HI.Config UMP.HI.Model Finset
variable {V F : Type} {s t : UMP.HI.State V F} {c : Config V}
  {x y b : V} {k j : ℕ} {H K : Finset V} {mask : V → Bool}

section

def Top (s : UMP.HI.State V F) (H : Finset V) :=
  H ∈ s.cuts ∧ ∀ K ∈ s.cuts, H ⊆ K → K ⊆ H

def Names (s : UMP.HI.State V F) (b : V) (H : Finset V) :=
  ∀ x, x ∈ H ↔ s.block x = b ∧ x ≠ b

def Shows (c : Config V) (s : UMP.HI.State V F) (H : Finset V) :=
  H.Nonempty ∧ ∃ b, c.real b = false ∧ Names s b H

structure Ridge (c : Config V) (s : UMP.HI.State V F) : Prop where
  shown : ∀ H, Top s H → Shows c s H
  read : ∀ H b, c.real b = false → H.Nonempty → Names s b H →
    H ∈ s.cuts ∧ Pending s b ∧ s.block b = b

theorem Ridge.iff (w : Ridge c s) (a : s.Blocks c.base) : Top s H ↔ Shows c s H := by
  refine ⟨w.shown _,?_⟩
  rintro ⟨ne,b,hb,e⟩
  obtain ⟨m,l,_⟩ := w.read _ _ hb ne e
  refine ⟨m,fun K mk sub y hy => (e y).mpr ⟨?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := ne
    exact (a.closed _ mk y hy x (sub hx)).trans ((e x).mp hx).1
  · rintro rfl
    exact Bool.noConfusion ((a.covered _ mk _ hy).symm.trans l.2)

variable [DecidableEq V]

theorem start (c : Config V) (A : V → V → F) : Ridge c (c.start A) := by
  constructor
  · exact fun _ u => (notMem_empty _ u.1).elim
  · rintro H b _ ⟨x,hx⟩ n
    obtain ⟨e,a⟩ := (n x).mp hx
    exact (a e).elim

variable [Fintype V]
open UMP.HI.State

theorem reg_iff (r : s.Register t k mask b) (x : V) :
    t.block x = b ↔ mask x = true := by
  refine ⟨fun e => ?_,r.rewrite⟩
  cases v : mask x with
  | true => rfl
  | false => exact v.symm.trans (r.repr _ ((r.stay v).symm.trans e))

theorem registered (r : s.Register t k mask b) :
    Names t b (cut mask b) := fun x => in_cut.trans (and_congr_left'
      (reg_iff r x).symm)

theorem reg_prev (r : s.Register t k mask b) (n : Names s y H)
    (ne : y ≠ b) (keep : ∀ x ∈ H, mask x = false) :
    Names t y H := by
  intro x
  cases e : mask x with
  | false => rw [r.stay e,n]
  | true =>
    have : x ∉ H := fun m => Bool.noConfusion (e.symm.trans (keep _ m))
    simp [this,r.rewrite e,Ne.symm ne]

end

/-! A registration redirects whole blocks to its bud. Old blocks that
survive at the top have exactly the same representative and members. -/
section
variable [DecidableEq V] [Fintype V]
open UMP.HI.State

theorem Ridge.register (w : Ridge c s) (r : s.Register t k mask b)
    (db : c.real b = false) (ne : (cut mask b).Nonempty)
    (a : s.Blocks c.base) : Ridge c t := by
  constructor
  · intro H top
    have m := top.1
    rw [r.cuts] at m
    rcases mem_insert.mp m with rfl|old
    · exact ⟨ne,b,db,registered r⟩
    obtain ⟨uh,y,hb,nam⟩ := w.shown H ⟨old,fun K hK sub =>
      top.2 K (by rw [r.cuts];exact mem_insert_of_mem hK) sub⟩
    by_cases e : ∃ x ∈ H, mask x = true
    · obtain ⟨x,hx,kx⟩ := e
      have sub : H ⊆ cut mask b := by
        intro v hv
        refine in_cut.mpr ⟨(r.whole _ _ (a.closed _ old _ hv _ hx)).trans kx,?_⟩
        rintro rfl
        exact Bool.noConfusion ((r.keep _ (a.covered _ old _ hv)).symm.trans r.bud.2)
      have eq := sub.antisymm (top.2 _ (by rw [r.cuts];exact mem_insert_self _ _) sub)
      rw [eq]
      exact ⟨ne,b,db,registered r⟩
    · have ny : y ≠ b := by
        rintro rfl
        obtain ⟨x,hx⟩ := uh
        exact e ⟨x,hx,r.repr _ ((nam x).mp hx).1⟩
      exact ⟨uh,y,hb,reg_prev r nam ny
        (fun z hz => Bool.eq_false_iff.mpr (fun u => e ⟨z,hz,u⟩))⟩
  · intro H y dy ne nam
    rw [r.cuts]
    by_cases e : y = b
    · subst y
      have eq : H = cut mask b := Finset.ext (fun x => (nam x).trans ((registered r) x).symm)
      exact ⟨mem_insert.mpr (.inl eq),r.bud,r.rewrite r.inside⟩
    have old : Names s y H := by
      intro x
      rw [nam]
      cases hx : mask x with
      | false => rw [r.stay hx]
      | true =>
        have miss : s.block x ≠ y := by
          intro e'
          obtain ⟨v,hv⟩ := ne
          have a := ((nam v).mp hv).1
          cases hv' : mask v with
          | true => exact e (a.symm.trans (r.rewrite hv'))
          | false => exact Bool.noConfusion (hx.symm.trans
              ((r.whole x v (e'.trans (a.symm.trans (r.stay hv')))).trans hv'))
        simp [miss,r.rewrite hx,Ne.symm e]
    obtain ⟨m,l,rb⟩ := w.read _ _ dy ne old
    refine ⟨mem_insert_of_mem m,?_⟩
    obtain ⟨v,hv⟩ := ne
    have block := ((old v).mp hv).1
    have miss : mask v = false := Bool.eq_false_iff.mpr
      (fun u => e (((nam v).mp hv).1.symm.trans (r.rewrite u)))
    have off : mask y = false := by
      exact (r.whole y v (rb.trans block.symm)).trans miss
    exact ⟨r.outside y off l,(r.stay off).trans rb⟩

end

/-! An ordinary discovery changes no auxiliary class. Immediate
contractions and both merge cases invoke the same registration theorem. -/
section
variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {P : UMP.HI.State V F → Prop} {E : Finset (V × V)}

omit [Fintype V] [Field F] [DecidableEq F] in
theorem Ridge.lower (w : Ridge c s) (fresh : c.FreshLine s y)
    (ry : c.real y = true) (rz : c.real (c.mate y) = true) (u : V) :
    Ridge c (c.lower (c.prepare s u y) (s.path u) y none) := by
  let t := c.lower (c.prepare s u y) (s.path u) y none
  have off {b} (db : c.real b = false) : c.pair y b = false := by
    apply Bool.eq_false_iff.mpr
    intro m
    rcases pair_names.mp m with rfl|rfl
    · exact Bool.noConfusion (db.symm.trans ry)
    · exact Bool.noConfusion (db.symm.trans rz)
  have same (b H) (db : c.real b = false) : Names t b H ↔ Names s b H := by
    have eq (x) : t.block x = b ↔ s.block x = b := by
      change (if c.pair y x then y else s.block x) = b ↔ _
      split
      · next e =>
        have ny : y ≠ b := fun g => Bool.noConfusion ((g ▸ ry : c.real b = true).symm.trans db)
        have nx : x ≠ b := fun g => Bool.noConfusion (e.symm.trans (g.symm ▸ off db))
        simp [ny,nx,fresh.own e]
      · rfl
    simp only [Names,eq]
  constructor
  · intro H h
    obtain ⟨n,b,db,l⟩ := w.shown H h
    exact ⟨n,b,db,(same b H db).mpr l⟩
  · intro H b db ne nam
    obtain ⟨m,⟨a,l⟩,e⟩ := w.read H b db ne ((same b H db).mp nam)
    have d := off db
    have n : b ≠ c.mate y := fun q => Bool.noConfusion ((q ▸ db : c.real (c.mate y) = false).symm.trans rz)
    refine ⟨m,⟨?_,?_⟩,?_⟩ <;> simp [Config.lower,Config.prepare,a,l,n,e,d]

theorem Ridge.step (w : Ridge c s) (tree : c.SearchTree P) (ids : c.Names P E)
    (aux : ∀ s, P s → c.Auxiliary s)
    (a : c.Facts k s) (h : c.model.Mutation P s k t)
    (ne : ∀ H ∈ t.cuts, H.Nonempty) : Ridge c t := by
  have core := tree.table _ h.ready.good
  have sp := tree.inv.space _ h.ready.good
  have reg {z : UMP.HI.State V F} {l : V → Bool} {u}
      (r : s.Register z k l u) (d : c.real u = false)
      (g : ∀ H ∈ z.cuts, H.Nonempty) : Ridge c z :=
    w.register r d (g _ (by rw [r.cuts];exact mem_insert_self _ _)) a.blocks
  cases h with
  | @grow i j x y scan _ _ slot inp un edge =>
    obtain ⟨p,_,side,ry,rz⟩ := core.virgin inp un
    change Ridge c (c.discover s k x y (c.model.edge s x (c.mate y)))
    change ∀ H ∈ (c.discover s k x y (c.model.edge s x (c.mate y))).cuts, _ at ne
    cases e : c.model.edge s x (c.mate y) with
    | false => exact w.lower (core.line p side) ry rz x
    | true =>
      rw [e] at ne
      have m := immediate_data (k := k) core sp p rfl (core.ord.slots _ _ _ slot).1
        (edge_iff.mp edge) (edge_iff.mp e)
      exact reg m.register (sp.dummy _) ne
  | @blossom h i j x y scan kh hh hi hj high low hit sep same =>
    obtain ⟨f,eq,r,branch⟩ := (tree.inv.shape scan kh hh hi hj high low hit sep same).found
    change Ridge c (c.merge s k x y)
    change ∀ H ∈ (c.merge s k x y).cuts, _ at ne
    by_cases diff : f.left ≠ f.right
    · rw [reuse_eq diff eq] at ne ⊢
      have m := (tree.inheritBud scan.good eq r diff).register c k x y
      exact reg m ((aux _ scan.good).zero _ (ids.bud scan.good eq r diff)) ne
    · obtain ⟨g,new⟩ := branch (not_not.mp diff)
      rw [new.merge eq] at ne ⊢
      have m := new.pivot_data (k := k) core sp r (tree.quiet _ scan.good)
      exact reg m.register (sp.dummy _) ne

end

/-! Every registered cut has one immutable birth round. No mutation
can alter the subfamily with timestamps strictly preceding this round. -/
section
variable {f g : Model.Frame V F}

def Earlier (k : ℕ) (f g : Model.Frame V F) :=
  ∀ i < k, ∀ H, H ∈ f.cuts ∧ f.tick H = i ↔ H ∈ g.cuts ∧ g.tick H = i

theorem Earlier.refl (f : Model.Frame V F) (k : ℕ) : Earlier k f f :=
  fun _ _ _ => Iff.rfl

theorem Earlier.trans {u : Model.Frame V F} (h : Earlier k f g) (m : Earlier j g u)
    (a : k ≤ j) : Earlier k f u :=
  fun i l H => (h i l H).trans (m i (l.trans_le a) H)

variable [DecidableEq V]
theorem prior (a : f.Enlarge K) (B : V → V → F) (o : Model.Tree V) :
    Earlier k f (f.add k K B o) := by
  intro i hi H
  by_cases e : H = K
  · subst H
    simp [Model.Frame.add,a.fresh,hi.ne']
  · simp [Model.Frame.add,e]

variable [Field F]
theorem earlier {S : Type} {m : Model S V} {q : S}
    (move : Model.Frame.Move m q f k g) : Earlier k f g := by
  cases move with
  | grow => exact Earlier.refl _ _
  | reuse _ _ h | pivot _ _ h => exact prior h _ _

end

/-! Instantiate the roster and search tree invariants on an arbitrary
completed basis dictionary, including every augmented unit column. -/
section
variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {P : UMP.HI.State V F → Prop} {E : Finset (V × V)}
    {A : V → V → F}

section

structure Tracker (c : Config V) (A : V → V → F) : Prop where
  exists_tree : ∃ P E, c.SearchTree P ∧ c.Names P E ∧
    (∀ s, P s → c.Auxiliary s) ∧ P (c.start A)
  support : ∀ x y, Adj A x y → x ∈ c.roots ∨ x ∈ c.input

open UMP.HI.Reverse UMP.Dictionary
variable {p r N : ℕ} {J : Selection p} {S : Selection r}

theorem named_tracker (M : Three.Data J S F) (bound : 2*p ≤ N) :
    let c := cfg J S N
    ∃ P, c.SearchTree (F := F) P ∧ c.Names P (originals (embed p r (N+1))) ∧
      (∀ s, P s → c.Auxiliary s) ∧ P (c.start (fill M (N+1))) := by
  let c := cfg J S N
  have ne : ∀ y ∈ c.input, c.mate y ≠ y := fun y hy => (setup_lines.distinct y hy).symm
  have bank := setup_bank (s := J) (Z := S) bound
  have rules := ((seed (N := N) M).rankRules bank (table_support M N)).search bank ne setup_lines.inv
  have inv := rules.invariant bank ne
  have init : c.Context (c.History (fill M (N+1))) (c.start (fill M (N+1))) :=
    (begins M N).1
  have arms := (inv.geometryLaw.recover bank ne).withForest ne
  have tree := (arms.withSimple Forest.low ne).fromEntries (fun _ h => h.2.2)
    (fun {_ _ _ _} h => Forest.entries
      (P := fun z => c.Context (c.History (fill M (N+1))) z ∧ c.Supply z) h.1)
  have tr := tree.with_exits (fun _ h => h.1.1.2.2)
  have forked := tr.forked (fun _ h => h.2)
  refine ⟨_,(tr.with_defaults (fun _ h => h.2)).tracked setup_lines forked,
    setup_lines.names forked,fun _ h => h.2.aux,⟨⟨?_,Exits.start _ _⟩,fun _ _ => rfl⟩,UMP.HI.Config.Roster.start _ _ _⟩
  exact ⟨⟨⟨⟨⟨init,init.2.1⟩,.start _ _⟩,.start _ _,(simple_start _ _).nd⟩,
    .start _ _⟩,quiet_start _ _⟩

theorem tracker (M : Three.Data J S F) (bound : 2*p ≤ N) :
    Tracker (cfg J S N) (fill M (N+1)) := by
  obtain ⟨P,tree,u,v⟩ := named_tracker M bound
  exact ⟨⟨P,_,tree,u,v⟩,table_support M N⟩

end

/-! An entire round preserves the old cut family, even if it stops
partway through a bucket at a successful inspection. -/
theorem Tracker.classify (q : Tracker c A) (e : c.before A k = .done s) :
    (∀ H, Top s H ↔ Shows c s H) ∧ (c.view s).Timed k := by
  obtain ⟨P,E,a,p,aux,init⟩ := q.exists_tree
  let I := fun j (u : UMP.HI.State V F) => c.Facts j u ∧ (c.view u).Timed j ∧ Ridge c u
  have base : I 0 (c.start A) :=
    ⟨⟨input_start q.support,age_start _,.start _ _,.start _ _⟩,.empty rfl,start c A⟩
  have keep (j) : c.model.Preserve P j (I j) := by
    intro u v step h
    obtain ⟨g,m⟩ := a.transition step h.1
    have clock := m.timed h.2.1
    exact ⟨g,clock,h.2.2.step a p aux h.1 step clock.nonempty⟩
  have z := a.inv.paths.updates.law.indexed init (a.fit init) (I := I) base
    (fun _ _ h => ⟨h.1.next,h.2.1.later,h.2.2⟩) keep k
  change Ensures _ _ (c.before A k) at z
  rw [e] at z
  change c.model.Ready P k s ∧ I k s at z
  exact ⟨fun _ => z.2.2.2.iff z.2.1.blocks,z.2.2.1⟩

theorem Tracker.round (q : Tracker c A) (e : c.before A k = .done s) :
    Earlier k (c.view s) (c.view (c.before A (k+1)).state) ∧
      (c.view (c.before A (k+1)).state).Timed k := by
  obtain ⟨P,_,a,_,_,init⟩ := q.exists_tree
  let I := fun u => c.Facts k u ∧ (c.view u).Timed k ∧ Earlier k (c.view s) (c.view u)
  have keep : c.model.Preserve P k I := by
    intro u v step h
    obtain ⟨g,m⟩ := a.transition step h.1
    exact ⟨g,m.timed h.2.1,h.2.2.trans (earlier m) le_rfl⟩
  obtain ⟨r,g,audit⟩ := a.stop init q.support e
  have law := a.inv.paths.updates.law
  obtain ⟨v,hv⟩ := c.model.lower_done k s
  have hr := keep.lower law r ⟨g,audit.clock,.refl _ _⟩
  rw [hv] at hr
  change c.model.Grown P k v ∧ I v at hr
  have hl := keep.hitUpper law hr.1 hr.2
  have w : c.before A (k+1) = c.model.upper k v := by
    change (c.before A k).next _ = _
    rw [e,Result.next,Model.round,hv,Result.next]
  rw [w]
  suffices m : I (c.model.upper k v).state from ⟨m.2.2,m.2.1⟩
  cases u : c.model.upper k v with
  | done t =>
    rw [u] at hl
    exact (show c.model.Ready P (k+1) t ∧ I t from hl).2
  | hit t j x y =>
    rw [u] at hl
    exact (show j = k ∧ c.model.Grown P k t ∧ I t ∧ c.model.ContactCursor t k x y
      from hl).2.2.1

/-! Every allocated pair remains in the dummy set through the
last successful inspection. Its block may meanwhile have grown. -/
theorem Tracker.carry (q : Tracker c A) (e : c.before A k = .done s)
    {I : UMP.HI.State V F → Prop} (base : I s)
    (keep : ∀ P, c.SearchTree P → c.model.Preserve P k I) :
    I (c.before A (k+1)).state := by
  obtain ⟨P,_,a,_,_,init⟩ := q.exists_tree
  specialize keep P a
  have r := (a.stop init q.support e).1
  have law := a.inv.paths.updates.law
  obtain ⟨v,hv⟩ := c.model.lower_done k s
  have hr := keep.lower law r base
  rw [hv] at hr
  change c.model.Grown P k v ∧ I v at hr
  have hl := keep.hitUpper law hr.1 hr.2
  have w : c.before A (k+1) = c.model.upper k v := by
    change (c.before A k).next _ = _
    rw [e,Result.next,Model.round,hv,Result.next]
  rw [w]
  cases u : c.model.upper k v with
  | done t =>
    rw [u] at hl
    exact (show c.model.Ready P (k+1) t ∧ I t from hl).2
  | hit t j x y =>
    rw [u] at hl
    exact (show j = k ∧ c.model.Grown P k t ∧ I t ∧ c.model.ContactCursor t k x y
      from hl).2.2.1

theorem keeps (h : c.model.Mutation P s k t) : s.dummy ⊆ t.dummy := by
  cases h with
  | @grow i j x y =>
    change _ ⊆ (c.discover s k x y _).dummy
    unfold Config.discover
    split
    · exact subset_insert _ _
    · exact Subset.rfl
  | @blossom h i j x y =>
    change _ ⊆ (c.merge s k x y).dummy
    unfold Config.merge
    split
    · exact Subset.rfl
    · split
      · split
        · exact Subset.rfl
        · exact subset_insert _ _
      · exact Subset.rfl

theorem Tracker.incl (q : Tracker c A) (l : j ≤ k)
    (done : ∀ i < k, c.before A i = .done (c.before A i).state) :
    (c.before A j).state.dummy ⊆ (c.before A k).state.dummy := by
  induction k with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero l;exact Subset.rfl
  | succ k ih =>
    rcases eq_or_lt_of_le l with e|w
    · rw [e]
    exact q.carry (done k (by omega)) (I := fun t => (c.before A j).state.dummy ⊆ t.dummy)
      (ih (by omega) (fun i b => done i (by omega)))
      (fun _ _ _ _ step sub => sub.trans (keeps step))

theorem Tracker.bud (q : Tracker c A) (done : c.before A k = .done s)
    (m : H ∈ s.cuts) (n : Names s b H) :
    ∃ e ∈ s.dummy, e.2 = b ∧ e.1 ∈ H ∧ e.2 ∉ H := by
  obtain ⟨P,E,a,p,aux,init⟩ := q.exists_tree
  have good := (a.stop init q.support done).1.good
  obtain ⟨u,l,r,d,_⟩ := (a.stamped p init q.support done).split H m
  refine ⟨u,l,?_,r,d⟩
  have g := ((aux _ good).same u l).symm.trans ((n _).mp r).1
  exact by_contra fun z => d ((n _).mpr ⟨g,z⟩)

/-! Exactly one allocated pair crosses each cut, including at the
state of an interrupted upper scan. -/
section
open UMP.Frozen

theorem Tracker.stamped (q : Tracker c A) (j : ℕ) :
    let t := (c.before A j).state
    ∀ H ∈ t.cuts, Chart.TipCut t.dummy H := by
  obtain ⟨P,E,a,p,_,init⟩ := q.exists_tree
  cases e : c.before A j with
  | done t => exact (a.stamped p init q.support e).split
  | hit t k x y => exact (a.hitAudit p init q.support e).2.1.2.2.split

omit [DecidableEq F] [Field F] [Fintype V] [DecidableEq V] in
theorem unique {q q' : V × V} (h : Chart.TipCut t.dummy H)
    (m : q ∈ t.dummy) (p : q' ∈ t.dummy) (l : Cross H q) (r : Cross H q') : q = q' := by
  obtain ⟨w,mem,_,_,sub⟩ := h
  have e : q = w := by_contra fun d => l (sub _ m d)
  have v : q' = w := by_contra fun d => r (sub _ p d)
  exact e.trans v.symm

end

end

end NR53.Ordinary.HI.Capture
