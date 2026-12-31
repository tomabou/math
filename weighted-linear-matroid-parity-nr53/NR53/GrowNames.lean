import NR53.ArmOutput

/-! An entire fork is represented by its pending names, together
with the original left name precisely in the reuse case. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}
variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

theorem arm_sub (ok : c.ChartSource s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (m : z ∈ f.arms) : s.block z ∈ entrances s f.arms := by
  obtain ⟨h,l,_⟩ := fork_ends ok.2.2.1 lx ly found
  rw [arm_names]
  rcases List.mem_append.mp m with i|j
  · exact List.mem_append_left _ (arm_member ok h i)
  · exact List.mem_append_right _ (arm_member ok l j)

theorem arm_mask (ok : c.ChartSource s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (u : V) :
    Union.inside s.block (entrances s f.arms) u = Union.inside s.block f.arms u := by
  apply Bool.eq_iff_iff.mpr
  simp only [Union.inside,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨z,m,eq⟩
    exact ⟨z,(in_entrances.mp m).1,eq⟩
  · rintro ⟨z,m,eq⟩
    exact ⟨s.block z,arm_sub ok lx ly found m,eq.trans (ok.1.2.2.fixed z).symm⟩

theorem reuse_mask (ok : c.ChartSource s) (lx : s.labeled x = true) (ly : s.labeled y = true)
    (found : s.fork x y = some f) (ne : f.left ≠ f.right) (u : V) :
    Union.inside s.block (entrances s f.arms ++ [f.left]) u = f.inside s u := by
  have e := arm_mask ok lx ly found u
  unfold Union.inside at *
  simp only [List.any_append,e,UMP.HI.Fork.inside,UMP.HI.Fork.seeds,ite_eq_right ne]
  simp [Bool.or_comm]

theorem eq_fresh (ok : c.ChartSource s) (h : s.known z = false) (v : V) :
    (s.block v == s.block z) = (v == z) := by
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact
    ⟨ok.1.1.single _ h _,fun e => congrArg s.block e⟩)

theorem mask_make (ok : c.ChartSource s) (sp : c.Space s)
    (inside : V → Bool) (p : List V) (h : ∀ u, Union.inside s.block p u = inside u)
    (x y : V) (u : V) :
    let d := c.make s x y inside
    Union.inside s.block (p ++ [d.bud,d.tip]) u = d.inside u := by
  have eq := h u
  unfold Union.inside at *
  simp only [List.any_append,eq,make,List.any_cons,List.any_nil,Bool.or_false,
    eq_fresh ok (sp.free _),Bool.or_assoc]

theorem pivot_mask (ok : c.ChartSource s) (sp : c.Space s) (lx : s.labeled x = true)
    (ly : s.labeled y = true) (found : s.fork x y = some f) (same : f.left = f.right)
    (z u : V) :
    let d := c.step s f z
    Union.inside s.block (entrances s f.arms ++ [d.bud,d.tip]) u = d.inside u := by
  apply mask_make ok sp
  intro v
  rw [arm_mask ok lx ly found]
  simp only [UMP.HI.Fork.inside,UMP.HI.Fork.seeds,ite_eq_left same]
  rfl

/-! The parent array is queried only at current class names. An
insertion writes a parent at the new bud. Internal nodes require no
individual rewrites. -/
section
variable {w : Shelves}

section

abbrev ForestData := Union.Links × Mem ℕ

def readIndex (n : ℕ) (b : ForestData) (w : Shelves) : ArmIndex :=
  (n,b.1,b.2,w.2.1)

structure Matches (e : V → ℕ) (t : UMP.HI.State V F) (b : ForestData) : Prop where
  sets : Union.Represents e t.block b.1
  pred : ∀ i, t.block i = i → Union.read b.2 (e i) = e (t.parent i)

theorem Matches.named {n : ℕ} {b : ForestData} (m : Matches e t b)
    (inj : Function.Injective e) (lim : logFactor (Fintype.card V) ≤ n)
    (ok : c.ChartSource t) (live : Housed e c t w) : Named e c t (readIndex n b w) :=
  ⟨inj,lim,m.sets,m.pred,fun _ h => live.seats ok h⟩

def bindTo (a : ArmIndex) (target back : ℕ) (p : Ids) : ForestData :=
  (Union.many a.2.1 a.1 target p,store a.2.2.1 target (back+1))

omit [Field F] [DecidableEq F] in
theorem binds (g : Named e c s a) (y x : V) (p : List V)
    (same : t.block = Union.contract s.block y p)
    (red : t.parent y = x)
    (outside : ∀ i, t.block i = i → i ≠ y → s.block i = i ∧ t.parent i = s.parent i) :
    Matches e t (bindTo a (e y) (e x) (Tape.raw e p)) := by
  constructor
  · rw [same]
    exact g.blocks.many g.cap _ _
  · intro i h
    by_cases eq : i = y
    · simp [bindTo,eq,red,Union.read,store_same]
    obtain ⟨fixed,b⟩ := outside i h eq
    simp only [bindTo,Union.read,store_other _ _ (g.inj.ne eq),b]
    exact g.pred _ fixed

def bindOld (a : ArmIndex) (q : Arms) : ForestData :=
  (Union.many a.2.1 a.1 q.1 (Tape.push q.2.2.2.2 q.1),a.2.2.1)

theorem bind_reuse (g : Named e c s a) (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (ne : f.left ≠ f.right) :
    Matches e (c.reuse s k x y f) (bindOld a (armsOf e s f)) := by
  have ok := scan.step.ready.good
  have tr := ok.2.2.1.tracked
  have eq := (tr.names.two _ _ (tr.exits.last found) (tr.exits.right found)
    ne (s.fork_spec found).1).1
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  have same : (c.reuse s k x y f).block =
      Union.contract s.block f.left (entrances s f.arms ++ [f.left]) := by
    funext i
    rw [Union.contract,reuse_mask ok lx ly found ne,eq]
    rfl
  constructor
  · simp only [same,bindOld,armsOf,Tape.push_raw]
    exact g.blocks.many g.cap _ _
  · intro i h
    apply g.pred
    rw [same,Union.contract] at h
    split at h
    · rw [← h,ok.1.2.2.fixed]
    · exact h

end

/-! A fresh name represents every and only the contracted classes.
All parent probes left outside that contraction remain valid. -/
section

def bindFresh (a : ArmIndex) (bud tip parent : ℕ) (p : Ids) :=
  bindTo a bud parent (Tape.push (Tape.push p bud) tip)

theorem binding (g : Named e c s a) (ok : c.ChartSource s)
    (y x : V) (p : List V) (cut : V → Bool)
    (unknown : s.known y = false) (mask : ∀ i, Union.inside s.block p i = cut i)
    (block : ∀ i, t.block i = if cut i then y else s.block i)
    (red : t.parent y = x) (out : ∀ i, cut i ≠ true → t.parent i = s.parent i) :
    Matches e t (bindTo a (e y) (e x) (Tape.raw e p)) := by
  apply binds g y x p _ red
  · intro i fixed ne
    rw [block] at fixed
    split at fixed
    next yes => exact (ne fixed.symm).elim
    next no => exact ⟨fixed,out i no⟩
  · funext i
    rw [block,Union.contract,mask,ok.2.2.1.tracked.table.fixed _ unknown]

omit [Fintype V] [Field F] [DecidableEq F] in
theorem exterior (c : Config V) (s : UMP.HI.State V F) (x y : V) (m : V → Bool)
    (z : V) (no : (c.make s x y m).inside z ≠ true) :
    m z ≠ true ∧ z ≠ (c.make s x y m).bud ∧ z ≠ (c.make s x y m).tip := by
  simp [make] at no ⊢
  tauto

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem inside_bind (e : V → ℕ) (a : ArmIndex) (p : List V) (x y z : V) :
    bindFresh a (e y) (e z) (e x) (Tape.raw e p) =
    bindTo a (e y) (e x) (Tape.raw e (p ++ [y,z])) := by
  rw [bindFresh,Tape.push_raw,Tape.push_raw,List.append_assoc]
  rfl

theorem bind_insert (g : Named e c s a) (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (m : c.NewArm s f z) :
    let d := c.step s f z
    Matches e (c.insertArm s k x y f d)
      (bindFresh a (e d.bud) (e d.tip) (e f.left) (Tape.raw e (entrances s f.arms))) := by
  have ok := scan.step.ready.good
  have sp := bank.beforeChart.space s ok
  obtain ⟨lx,ly,_⟩ := scan.contacts bank
  let d := c.step s f z
  dsimp only
  rw [inside_bind]
  apply binding g ok _ _ _ d.inside (sp.free _) (pivot_mask ok sp lx ly found m.same z)
    (fun _ => rfl)
  · change s.redirect d d.bud = d.c
    simp [UMP.HI.State.redirect]
  · intro i no
    obtain ⟨_,b,h⟩ := exterior _ _ _ _ _ i no
    change s.redirect d i = _
    exact (show s.redirect d i = s.parent i by
      rw [UMP.HI.State.redirect,ite_eq_right (not_or.mpr ⟨b,h⟩),
        ite_eq_right (fun o => no o.1)])

end

/-! A discovered pair consists of two untouched singleton classes.
The immediate case joins the pair and the two fresh names in one go. -/
section

def pairTape (y z : ℕ) := Tape.push (Tape.push Tape.nil y) z

omit [Fintype V] [Field F] [DecidableEq F] [DecidableEq V] in
theorem pairTape_eq (e : V → ℕ) (y z : V) : pairTape (e y) (e z) = Tape.raw e [y,z] := by
  rw [pairTape,← Tape.raw_nil e,Tape.push_raw,Tape.push_raw]
  rfl

theorem pair_mask (ok : c.ChartSource s) (v : c.Virgin s y) (i : V) :
    Union.inside s.block [y,c.mate y] i = c.pair y i := by
  have a : s.known y = false := (v.fresh y (.inl rfl)).1
  have b : s.known (c.mate y) = false := (v.fresh _ (.inr rfl)).1
  simp only [Union.inside,List.any_cons,List.any_nil,eq_fresh ok a,eq_fresh ok b,
    Bool.or_false,UMP.HI.Config.pair]

theorem bind_simple (g : Named e c s a) (ok : c.ChartSource s) (v : c.Virgin s y)
    (x : V) (k : ℕ) :
    Matches e (c.discover s k x y false)
      (bindTo a (e y) (e x) (pairTape (e y) (e (c.mate y)))) := by
  rw [pairTape_eq]
  apply binding g ok _ _ _ (c.pair y) (v.fresh y (.inl rfl)).1 (pair_mask ok v)
    (fun _ => rfl)
  · simp [discover,lower,UMP.HI.Config.prepare,UMP.HI.Config.pair]
  · intro i h
    exact ite_eq_right h

theorem bind_instant (g : Named e c s a) (ok : c.ChartSource s) (sp : c.Space s)
    (v : c.Virgin s y) (x : V) (k : ℕ) :
    let d := c.make s x y (c.pair y)
    Matches e (c.discover s k x y true)
      (bindFresh a (e d.bud) (e d.tip) (e x) (pairTape (e y) (e (c.mate y)))) := by
  let d := c.make s x y (c.pair y)
  dsimp only
  rw [pairTape_eq,inside_bind]
  apply binding g ok _ _ _ d.inside (sp.free _) (mask_make ok sp _ _ (pair_mask ok v) x y)
  · intro i
    change (if d.inside i then d.bud else (c.prepare s x y).block i) = _
    by_cases h : d.inside i = true
    · simp [h,d]
      rfl
    obtain ⟨out,_,_⟩ := exterior _ _ _ _ _ _ h
    rw [ite_eq_right h,ite_eq_right h]
    exact ite_eq_right out
  · change (c.prepare s x y).redirect d d.bud = d.c
    simp [UMP.HI.State.redirect]
  · intro i no
    obtain ⟨out,b,h⟩ := exterior _ _ _ _ _ i no
    change (c.prepare s x y).redirect d i = _
    rw [UMP.HI.State.redirect,ite_eq_right (not_or.mpr ⟨b,h⟩),ite_eq_right (fun o => no o.1)]
    exact ite_eq_right out

end

end

end NR53.Ordinary.HI
