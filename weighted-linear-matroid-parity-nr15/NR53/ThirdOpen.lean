import NR53.HIEntry
import UMP.ThreePanelValid
import NR53.DuelResult

/-! A frozen length-three bank at any valid entrance. Negative
answers persist on every committed path, including at its own center. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Third
open Finset UMP.Dictionary.Three UMP.Dictionary.Three.Batch UMP.Root
variable {F : Type} [Field F] [DecidableEq F] {r p : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r}
  {m : Bank J S F} {i : ↥J} {j k : New J} {x y : ↥S}

section

omit [DecidableEq F] in
theorem blocked (h : Completed A J S) (l : Lower A J S 3) : Blocked A J := by
  intro u a b
  have z := endpoint_lower h (HI.independent.mpr b) l
  have e : insert u J \ J = {u} := by ext v; simp; grind
  rw [distance,sdiff_eq_empty_iff_subset.mpr (subset_insert _ _),e,card_empty,
    card_singleton,card_insert_of_notMem a] at z
  omega

abbrev can (m : Bank J S F) (i : ↥J) :=
  ∃ t, legal J S m (i,false) (i,true) t

abbrev applyStep (m : Bank J S F) (i : ↥J) (j k : New J) (x y : ↥S) :=
  (machine J S F).commit m (i,false) (i,true) (path j k x y)

theorem stays_closed (ok : legal J S m (i,false) (i,true) (path j k x y))
    (u : ↥J) (w : can (applyStep m i j k x y) u) : can m u ∧ u ≠ i := by
  have c₀ : ∀ x, x ∈ roots S := by intro; simp [roots]
  have c₁ : ∀ x, x ∈ unused J := by intro; simp [unused]
  have o := UnitStep.Stack.origin_model F (↥S)
  have b := o.rise (New J) (roots S) c₀
  have t := b.rise (Old J) (unused J) c₁
  obtain ⟨step,_⟩ := t.next m _ _ _ _ (t.fresh m) ok
  obtain ⟨p,hp⟩ := w
  have ind := (t.correct (applyStep m i j k x y)).sound _ _ _ hp
  have before := step.valid.ties _ _ ind
  constructor
  · by_contra bad
    have none := ((t.correct m).none_iff (u,false) (u,true) (t.fresh m)).mpr bad
    exact ((t.correct m).run (u,false) (u,true) _ (t.fresh m)).2.2.2 none before
  · rintro rfl
    have a := step.valid.left _ (UnitStep.liveLeft ind)
    exact (independent_iff _ _).mp a (fun _ _ => mul_comm _ _)

def Together (m : Bank J S F) (i : ↥J) (j k : New J) (x y : ↥S) :=
  Cross (m.1 (i,false)) (m.1 (i,true)) j k ∧ Cross (m.2.1 j) (m.2.1 k) x y ∧
  m.2.2 x = true ∧ m.2.2 y = true ∧ x ≠ y

omit [DecidableEq F] in
theorem can_iff : can m i ↔ ∃ j k x y, Together m i j k x y := by
  constructor
  · rintro ⟨⟨⟨j,k⟩,⟨x,y⟩,_⟩,h⟩
    exact ⟨j,k,x,y,h⟩
  · rintro ⟨j,k,x,y,h⟩
    exact ⟨path j k x y,h⟩

end

/-! Each update consumes two current singletons and gives an actual
shortest augmentation. A full sweep or reaching the cap suffices. -/
section

structure Series (h : Completed A J S) (m : Bank J S F) (K : Selection p)
    (T : Selection r) (a : ℕ) : Prop where
  low : Lower A J S 3
  bank : Inv (HI.completed.mp h) K T m
  chain : ∃ q, NR53.Path A J S K T q ∧ (∀ x ∈ q, x.card = 3) ∧ q.length = a

variable {h : Completed A J S} {a d : ℕ}

theorem Series.begin (lo : Lower A J S 3) :
    Series h (startBank (UMP.Dictionary.fundamental (HI.completed.mp h))) J S 0 :=
  ⟨lo,begin_inv _ (blocked h lo),[],.start h,by simp,rfl⟩

theorem Series.next (u : Series h m K T a) (c : Together m i j k x y) :
    Series h (applyStep m i j k x y) (change K i j k) (drop T x y) (a+1) := by
  have z : legal J S m (i,false) (i,true) (path j k x y) := c
  obtain ⟨sh,len,w⟩ := u.bank.hit (blocked h u.low) z
  obtain ⟨q,old,all,rfl⟩ := u.chain
  have b := (HI.shortest old.ends.2.1 sh w.done (show drop T x y ⊆ T from sdiff_subset)).1
  refine ⟨u.low,w,_,.step old b,?_,rfl⟩
  intro v hv
  rcases List.mem_cons.mp hv with rfl|e
  · rw [card_diff]; exact len
  · exact all v e

theorem Series.exhausted (u : Series h m K T a) (z : ∀ i, ¬ can m i) :
    Lower A K T 5 := by
  have gap : ¬∃ w, UnitStep.Stack.Candidate (legal J S m) (centers J) w := by
    rintro ⟨⟨⟨u,v⟩,w⟩,mem,ok⟩
    obtain ⟨i,rfl,rfl⟩ := (centers_mem J).mp mem
    exact z i ⟨w,ok⟩
  intro V W g
  exact u.bank.close (blocked h u.low) gap V (HI.gain (HI.completed.mpr u.bank.done) g)

theorem Series.end_block (u : Series h m K T a)
    (exists3 : ∃ V W, Augment A J S V W ∧ distance J V = 3)
    (pos : 0 < d) (done : a = d ∨ ∀ i, ¬ can m i) :
    Window A J S K T 3 a ∧ (d ≤ a ∨ Lower A K T 4) := by
  have post : d ≤ a ∨ Lower A K T 4 := done.imp (·.ge)
    (fun z V W g => (show 4 ≤ 5 by decide).trans (u.exhausted z V W g))
  refine ⟨⟨by decide,?_,u.low,u.chain⟩,post⟩
  rcases post with high|endLo
  · omega
  by_contra! neg
  obtain ⟨q,qh,_,rfl⟩ := u.chain
  have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero neg)
  subst q
  cases qh
  obtain ⟨V,W,g,l⟩ := exists3
  have := endLo V W g
  omega

end

/-! Both physical panels have the same shape. The low panel is
transposed relative to the frozen exchange table. Inactive coordinates
are physically zero, so there is no hidden restriction of a scan. -/
section
open Buffered
variable {z : Roster} {o : Order J S z} {L H : Buffered.Panel F}

section

def line (o : Order J S z) (i : ↥J) (b : Bool) := 2*(o.pairs i).val + leg b

omit [Field F] [DecidableEq F] in
theorem line_lt (o : Order J S z) (i : ↥J) (b : Bool) : line o i b < r := by
  have := (o.pairs i).isLt
  have := o.rows
  cases b <;> simp [line,leg] <;> omega

structure Reads (o : Order J S z) (m : Bank J S F) (T : Selection r)
    (L H : Buffered.Panel F) : Prop where
  low : ∀ i b (j : New J), atEntry L (line o i b) j.val.val = m.1 (i,b) j
  high : ∀ (j : New J) (t : ↥S), atEntry H t.val.val j.val.val = m.2.1 j t
  used : ∀ u : Fin p, ∀ v : Fin r, atEntry H v.val u.val ≠ 0 → u ∉ J ∧ v ∈ T

theorem low_formula (m : Bank J S F) (i : ↥J) (j k : New J) (x y : ↥S) (v : Old J) (u : New J) :
    (applyStep m i j k x y).1 v u =
      eliminate2 (m.1 (i,false)) (m.1 (i,true)) j k (m.1 v) u := by
  simp only [applyStep,machine,UnitStep.Stack.Device.rise,path,UnitStep.Stack.correct_eq]

theorem high_formula (m : Bank J S F) (i : ↥J) (j k : New J) (x y : ↥S)
    (v : New J) (u : ↥S) :
    (applyStep m i j k x y).2.1 v u =
      eliminate2 (m.2.1 j) (m.2.1 k) x y (m.2.1 v) u := by
  simp only [applyStep,machine,UnitStep.Stack.Device.rise,path,UnitStep.Stack.correct_eq]

abbrev proper (H : Buffered.Panel F) (j k : New J) (x y : ↥S) :=
  Lex H r x.val.val y.val.val j.val.val k.val.val

variable {w : ℕ} {now : Bool}

theorem Reads.update (q : Reads o m T L H) (u : proper H j k x y) (t : p ≤ w) (i : ↥J) :
    Reads o (applyStep m i j k x y) (drop T x y)
      (commit L r w (line o i false) (line o i true) j.val.val k.val.val now)
      (commit H r w x.val.val y.val.val j.val.val k.val.val now) := by
  refine ⟨?_,?_,?_⟩
  · intro v b a
    have e := a.val.isLt.trans_le t
    rw [low_formula,at_commit (line_lt o v b) e,
      at_transpose L (line_lt o v b) e (line_lt o i false) (line_lt o i true)]
    simp only [q.low,eliminate2,UMP.Root.minor2]
  · intro v a
    have e := v.val.isLt.trans_le t
    rw [high_formula,at_commit a.val.isLt e,
      at_pivot H a.val.isLt e x.val.isLt y.val.isLt]
    simp only [q.high,eliminate2,UMP.Root.minor2]
  · intro v a nz
    have e := v.isLt.trans_le t
    constructor
    · intro ev
      have dead (b : Fin r) : atEntry H b.val v.val = 0 :=
        by_contra fun w => (q.used v b w).1 ev
      apply nz
      rw [at_commit a.isLt e,at_pivot H a.isLt e x.val.isLt y.val.isLt]
      simp [dead]
    · apply mem_sdiff.mpr
      constructor
      · by_contra na
        have dead (v : Fin p) : atEntry H a.val v.val = 0 :=
          by_contra fun w => na (q.used v a w).2
        exact nz (clear_row a.isLt e x.val.isLt y.val.isLt (dead v) (dead _) (dead _))
      · intro mem
        apply nz
        apply u.zero e
        rcases mem_insert.mp mem with eq|eq
        · exact Or.inl (congrArg Fin.val eq)
        · exact Or.inr (congrArg Fin.val (mem_singleton.mp eq))

end

/-! The row test uses actual pair and unit numbers. A nonzero
minor certifies that all indices are real and the units are live. -/
section

def test (r p : ℕ) (L H : Buffered.Panel F) (t : ℕ) (c k : Mem ℕ) : Duel.Test F :=
  (((r,p),H),(c,k),rowAt L p (2*t),rowAt L p (2*t+1))

variable {c d : Mem ℕ}
abbrev atCenter (o : Order J S z) (L H : Buffered.Panel F) (i : ↥J) (c d : Mem ℕ) :=
  test r p L H (o.pairs i).val c d

omit [DecidableEq F] in
theorem Reads.low_test (q : Reads o m T L H) :
    Cross (Duel.f (atCenter o L H i c d)) (Duel.g (atCenter o L H i c d)) j.val.val k.val.val ↔
      Cross (m.1 (i,false)) (m.1 (i,true)) j k := by
  have a (v : New J) : atEntry L (2*(o.pairs i).val) v.val.val = m.1 (i,false) v :=
    q.low i false v
  have b (v : New J) : atEntry L (2*(o.pairs i).val+1) v.val.val = m.1 (i,true) v :=
    q.low i true v
  simp only [Cross,Duel.f,Duel.g,atCenter,test,rowAt,tab,j.val.isLt,k.val.isLt,↓reduceIte,a,b]

omit [DecidableEq F] in
theorem Reads.high_test (q : Reads o m T L H) :
    wedge (column H j.val.val) (column H k.val.val) x.val.val y.val.val ≠ 0 ↔
      Cross (m.2.1 j) (m.2.1 k) x y := by
  simp only [wedge,column,q.high,Cross,sub_ne_zero]

omit [DecidableEq F] in
theorem Reads.eligible (q : Reads o m T L H) (f : can m i) :
    Duel.Eligible (atCenter o L H i c d) := by
  obtain ⟨j,k,x,y,a,b,_⟩ := can_iff.mp f
  exact ⟨j.val.val,k.val.val,x.val.val,y.val.val,j.val.isLt,k.val.isLt,
    q.low_test.mpr a,x.val.isLt,y.val.isLt,q.high_test.mpr b⟩

omit [DecidableEq F] in
theorem Reads.real (q : Reads o m T L H) (j k : Fin p) (x y : Fin r)
    (e : wedge (column H j.val) (column H k.val) x.val y.val ≠ 0) :
    j ∉ J ∧ k ∉ J ∧ x ∈ T ∧ y ∈ T := by
  unfold wedge column at e
  by_cases f : atEntry H x.val j.val * atEntry H y.val k.val = 0
  · have nz : atEntry H y.val j.val * atEntry H x.val k.val ≠ 0 :=
      fun z => e (by rw [z,f,sub_zero])
    obtain ⟨a,b⟩ := q.used j y (left_ne_zero_of_mul nz)
    obtain ⟨u,v⟩ := q.used k x (right_ne_zero_of_mul nz)
    exact ⟨a,u,v,b⟩
  · obtain ⟨a,b⟩ := q.used j x (left_ne_zero_of_mul f)
    obtain ⟨u,v⟩ := q.used k y (right_ne_zero_of_mul f)
    exact ⟨a,u,b,v⟩

theorem Reads.winner {h : Completed A J S} {a b u v : ℕ}
    (q : Reads o m T L H) (h' : Inv (HI.completed.mp h) K T m)
    (ok : Duel.Win (atCenter o L H i c d) a b u v) :
    ∃ (j k : New J) (x y : ↥S),
      a = j.val.val ∧ b = k.val.val ∧ u = x.val.val ∧ v = y.val.val ∧
      Together m i j k x y ∧ proper H j k x y := by
  obtain ⟨ha,hb,lo,lex⟩ := ok
  obtain ⟨aa,bb,uu,vv⟩ := q.real ⟨a,ha⟩ ⟨b,hb⟩ ⟨u,lex.left⟩ ⟨v,lex.right⟩ lex.nonzero
  let j : New J := ⟨⟨a,ha⟩,mem_sdiff.mpr ⟨mem_univ _,aa⟩⟩
  let k : New J := ⟨⟨b,hb⟩,mem_sdiff.mpr ⟨mem_univ _,bb⟩⟩
  let x : ↥S := ⟨⟨u,lex.left⟩,h'.sub uu⟩
  let y : ↥S := ⟨⟨v,lex.right⟩,h'.sub vv⟩
  refine ⟨j,k,x,y,rfl,rfl,rfl,rfl,?_,lex⟩
  exact ⟨(q.low_test (c := c) (d := d)).mp lo,q.high_test.mp lex.nonzero,
    (h'.mask x).mpr uu,(h'.mask y).mpr vv,fun e =>
      lex.different (congrArg (fun t : ↥S => t.val.val) e)⟩

end

/-! From ordinary coordinates to the frozen low and high leg of
each unused pair. Any nonzero singleton pivot gives the same multiplier. -/
section
open UMP.Dictionary UMP.UnitPhase

def value (C : Grid F) (i j : ℕ) (b : Bool) := C i (2*j+leg b)

def markAt (s : Mem Bool) (Y : Grid F) (j i : ℕ) :=
  s i && !(decide (value Y i j false = 0))

def splitAt (Y : Grid F) (r j i : ℕ) : Bool × F :=
  if i < r then (true,-(value Y i j true / value Y i j false)) else (false,0)

def splitLeg (r : ℕ) (s : Mem Bool) (Y : Grid F) (j : ℕ) :=
  splitAt Y r j (Duel.seek r (markAt s Y j))

structure Charted (h : Completed A J S) (o : Order J S z) (a : Answer) (C Y : Grid F) : Prop where
  lo : Lower A J S 3
  marks : Greedy.Marks a.1 J
  units : Greedy.Marks a.2 S
  selected : ∀ (i : ↥J) (j : Fin p) (b e : Bool),
    value C (line o i b) j.val e = fundamental (HI.completed.mp h) (.inl (i,b)) (j,e)
  unit : ∀ (i : ↥S) (j : Fin p) (b : Bool),
    value Y i.val.val j.val b = residual (HI.completed.mp h) j b i

variable {h : Completed A J S} {a : Answer} {C Y : Grid F}

theorem Charted.split (q : Charted h o a C Y) (j : New J) :
    splitLeg r a.2 Y j.val.val = pick (HI.completed.mp h) j.val := by
  let t := Duel.seek r (markAt a.2 Y j.val.val)
  let D := HI.completed.mp h
  have eq : splitLeg r a.2 Y j.val.val = splitAt Y r j.val.val t := rfl
  rw [eq,splitAt]
  split
  next lt =>
    have w := Duel.seek_ok (q := markAt a.2 Y j.val.val) lt
    change markAt a.2 Y j.val.val t = true at w
    simp only [markAt,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at w
    let v : ↥S := ⟨⟨t,lt⟩,(q.units ⟨t,lt⟩).mp w.1⟩
    have nz : residual D j.val false v ≠ 0 := by rw [← q.unit];exact w.2
    change (true,-(value Y v.val.val j.val.val true / value Y v.val.val j.val.val false)) =
      pick D j.val
    rw [q.unit,q.unit]
    have y := pick_zero D (blocked h q.lo) (mem_sdiff.mp j.property).2 v
    cases z : pick D j.val with
    | mk b l =>
      rw [z] at y
      cases b
      · have x : l = 0 := by
          unfold pick UMP.Dictionary.Three.choose at z
          split at z
          · exact (congrArg Prod.snd z).symm
          · exact (Bool.false_ne_true (congrArg Prod.fst z).symm).elim
        simp [x] at y
        exact (nz y).elim
      · simp only [Bool.not_true] at y
        refine Prod.ext rfl ?_
        change -(residual D j.val true v / residual D j.val false v) = l
        rw [← neg_div,div_eq_iff nz]
        exact (neg_eq_of_add_eq_zero_right y)
  next nlt =>
    unfold pick UMP.Dictionary.Three.choose
    split
    · rfl
    next v found =>
      have nz : residual D j.val false v ≠ 0 := by simpa using List.find?_some found
      apply (nlt _).elim
      apply Duel.seek_lower (q := markAt a.2 Y j.val.val) v.val.isLt
      have m := (q.units v.val).mpr v.property
      simp only [markAt,m,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
      rw [q.unit]
      exact nz

theorem charted (x : Input F) {a : Answer} {o : Order (pairsAt x a) (unitsAt x a) z}
    (h : Valid (x,a)) (l : Len.Floor (x,a) 3) :
    Charted (A := x.matrix) h o a (coords x z) (Greedy.loadRows x.rows x.pairs z (coords x z)) := by
  refine ⟨l,fun v => by simp [Input.decode],fun v => by simp [singles],?_,?_⟩
  · intro i j b e
    exact HI.coordinate x o h (.inl (i,b)) j e
  · intro i j b
    rw [value,Greedy.loadRows]
    dsimp only
    rw [tab_in _ _ i.val.isLt]
    exact (congrArg (fun n => coords x z n (2*j.val+leg b)) (Greedy.load_id o i)).trans
      (HI.coordinate x o h (.inr i) j b)

end

/-! A single scan per pair followed by two rectangular tables.
Rows and columns outside the comparison universe are initially zero. -/
def legs (r p : ℕ) (s : Mem Bool) (Y : Grid F) :=
  tab (false,(0:F)) p (splitLeg r s Y)

def lowArray (r p : ℕ) (C : Grid F) (q : Mem (Bool × F)) :=
  rectangle r p (fun i j => -(value C i j (q j).1 + (q j).2 * value C i j (!(q j).1)))

def highArray (r p : ℕ) (a : Answer) (Y : Grid F) (q : Mem (Bool × F)) :=
  rectangle r p (fun i j => if a.2 i && !a.1 j then value Y i j (!(q j).1) else 0)

def arrays (r p : ℕ) (a : Answer) (C Y : Grid F) :=
  let q := legs r p a.2 Y
  (fresh (lowArray r p C q),fresh (highArray r p a Y q))

theorem Charted.arrays_ok {h : Completed A J S} {a : Answer} {C Y : Grid F}
    (q : Charted h o a C Y) :
    Reads o (startBank (UMP.Dictionary.fundamental (HI.completed.mp h))) S
      (arrays r p a C Y).1 (arrays r p a C Y).2 := by
  have w (v : New J) : legs r p a.2 Y v.val.val = pick (HI.completed.mp h) v.val :=
    (tab_in _ _ v.val.isLt).trans (q.split v)
  refine ⟨?_,?_,?_⟩
  · intro i b j
    simp only [arrays,at_fresh,lowArray,rectangle,tab_in _ _ (line_lt o i b),tab_in _ _ j.val.isLt,
      w,q.selected,startBank,choice_eq]
  · intro j t
    have x : a.1 j.val.val = false :=
      Bool.eq_false_iff.mpr (mt (q.marks _).mp (mem_sdiff.mp j.property).2)
    have l := (q.units t.val).mpr t.property
    simp only [arrays,at_fresh,highArray,rectangle,tab_in _ _ t.val.isLt,tab_in _ _ j.val.isLt,
      x,l,Bool.not_false,Bool.and_self,↓reduceIte,w,q.unit,startBank,choice_eq,
      UMP.UnitPhase.residual]
  · intro u v y
    simp only [arrays,at_fresh,highArray,rectangle,tab_in _ _ v.isLt,tab_in _ _ u.isLt] at y
    split at y
    next f =>
      obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp f
      exact ⟨fun e => by simp [(q.marks _).mpr e] at b,(q.units _).mp a⟩
    · exact (y rfl).elim

def initial (x : Input F) (a : Answer) :=
  let b := roster (x,a)
  let C := coords x b
  arrays x.rows x.pairs a C (Greedy.loadRows x.rows x.pairs b C)

theorem initial_ok {x : Input F} {a : Answer} (h : Valid (x,a)) (l : Len.Floor (x,a) 3)
    (o : Order (pairsAt x a) (unitsAt x a) (roster (x,a))) :
    Reads o (startBank (UMP.Dictionary.fundamental (HI.completed.mp h))) (unitsAt x a)
      (initial x a).1 (initial x a).2 :=
  (charted x h l).arrays_ok

end

end NR53.Ordinary.Third
