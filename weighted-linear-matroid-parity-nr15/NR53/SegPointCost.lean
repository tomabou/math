import NR53.SegLaws
import NR53.StackFold
import NR53.FixedLogic

/-! A deferred operation at a node is composed after all earlier ones. Pushing it into the children before descent preserves every leaf, independent of the order of past range edits. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Seg
section
variable {F X V H E : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j a r s t w c l d : ℕ}
variable {C : Laws V H E} {z y b : File H E} {f g : Mem V} {u v : E}

def stamp (C : Laws V H E) (z : File H E) (p : ℕ) (u : E) :=
  store z p (C.apply u (z p).1,C.chain u (z p).2)

def push (C : Laws V H E) (z : File H E) (p w : ℕ) :=
  stamp C (stamp C z (p+1) (z p).2) (p+w) (z p).2

def pull (C : Laws V H E) (z : File H E) (p w : ℕ) :=
  store z p (C.join (z (p+1)).1 (z (p+w)).1,C.unit)

theorem stable_stamp : Stable p d z (stamp C z p u) := Stable.write _

theorem stable_push : Stable p (d+1) z (push C z p (2*2^d)) :=
  (stable_stamp.grow left).trans (stable_stamp.grow right)

theorem stable_pull : Stable p d z (pull C z p w) := Stable.write _

theorem Packed.stamp (v : Packed C d p a z f) :
    Packed C d p a (Seg.stamp C z p u) (C.act u ∘ f) := by
  have w : C.holds (values a d (C.act u ∘ f)) (Seg.stamp C z p u p).1 := by
    simpa only [Seg.stamp,store_same,values,Set.image_image,Function.comp_def] using
      C.onMap v.root u
  cases d with
  | zero => exact w
  | succ d =>
    obtain ⟨_,g,e,l,r⟩ := v
    refine ⟨w,g,?_,l.write_parent not_left _,r.write_parent not_right _⟩
    intro i b
    simp only [Seg.stamp,store_same,C.compose,Function.comp_apply,e i b]

theorem Packed.children (v : Packed C (d+1) p a z f) :
    Packed C d (p+1) a (push C z p (2*2^d)) f ∧
      Packed C d (p+2*2^d) (a+2^d) (push C z p (2*2^d)) f := by
  obtain ⟨_,g,e,l,r⟩ := v
  have t : Stable (p+1) d z (Seg.stamp C z (p+1) (z p).2) := stable_stamp
  have a₁ := (l.stamp (u:=(z p).2)).other_right (stable_stamp (C:=C) (p:=p+2*2^d) (u:=(z p).2))
  have a₂ := (r.other_left t).stamp (u:=(z p).2)
  refine ⟨a₁.congr ?_,a₂.congr ?_⟩
  · exact fun i g => (e i (by rw [split];exact Or.inl g)).symm
  · exact fun i g => (e i (by rw [split];exact Or.inr g)).symm

theorem Packed.pair (l : Packed C d (p+1) a z f)
    (r : Packed C d (p+2*2^d) (a+2^d) z f) :
    Packed C (d+1) p a (pull C z p (2*2^d)) f := by
  refine ⟨?_,f,?_,l.write_parent not_left _,r.write_parent not_right _⟩
  · simp only [pull,store_same,values,split,Set.image_union]
    exact C.onUnion l.root r.root
  · intro i _
    simp [pull,C.neutral]

/-! To read a leaf without writes, apply deferred operations on the return path. An operation still at a parent is later than every operation held below it. -/
abbrev Key (H E : Type) := ((ℕ × ℕ) × ℕ) × ℕ × File H E

def tip (x : Key H E) := (x.2.2 x.1.1.1).1
def child (x : Key H E) : Key H E :=
  let p := x.1.1.1
  let a := x.1.1.2
  let w := x.1.2
  let m := w/2
  if x.2.1 < a+m then (((p+1,a),m),x.2)
  else (((p+w,a+m),m),x.2)

def mapUp (C : Laws V H E) (x : Key H E × H) := C.apply (x.1.2.2 x.1.1.1.1).2 x.2

def atLeaf (C : Laws V H E) (d p a w i : ℕ) (z : File H E) :=
  StackFold.run tip (fun _ => true) child (mapUp C) d (((p,a),w),i,z)

theorem Packed.at_leaf (h : Packed C d p a z f) (e : i ∈ region a d) :
    C.holds {f i} (atLeaf C d p a (2^d) i z) := by
  induction d generalizing p a f with
  | zero =>
    have v : values a 0 f = {f i} := by
      have t : region a 0 = {i} := by
        rw [mem_region] at e
        ext j
        rw [mem_region,Set.mem_singleton_iff]
        simp only [pow_zero] at *
        omega
      simp [values,t]
    rw [← v]
    exact h.root
  | succ d ih =>
    obtain ⟨_,g,r,l,b⟩ := h
    have h₀ : 2*2^d/2 = 2^d := by omega
    have u := mem_region.mp e
    rw [pow_succ'] at u
    rw [r i e]
    simp only [atLeaf,StackFold.run,child,mapUp,pow_succ',h₀,↓reduceIte]
    by_cases v : i < a+2^d
    · rw [ite_eq_left v]
      simpa only [atLeaf,Set.image_singleton] using C.onMap (ih l (mem_region.mpr ⟨u.1,v⟩)) (z p).2
    · rw [ite_eq_right v]
      simpa only [atLeaf,Set.image_singleton] using
        C.onMap (ih b (mem_region.mpr ⟨by omega,by omega⟩)) (z p).2

/-! Edit a half-open interval recursively. Descent is needed only when an endpoint cuts the current interval. The two children modify the same file consecutively. -/
section
variable {q : ℕ × ℕ}

def cut (a w j : ℕ) := decide (a < j) && decide (j < a+w)
def branch (a w : ℕ) (q : ℕ × ℕ) := cut a w q.1 || cut a w q.2
def inside (q : ℕ × ℕ) (i : ℕ) := !(decide (i < q.1)) && decide (i < q.2)
def modify (C : Laws V H E) (q : ℕ × ℕ) (u : E) (f : Mem V) : Mem V :=
  fun i => if inside q i then C.act u (f i) else f i

def across (C : Laws V H E) (p a : ℕ) (q : ℕ × ℕ) (u : E) (z : File H E) :=
  if inside q a then stamp C z p u else z

def edit (C : Laws V H E) (q : ℕ × ℕ) (u : E) : ℕ → ℕ → ℕ → File H E → File H E
  | 0,p,a,z => across C p a q u z
  | d+1,p,a,z =>
    let w := 2*2^d
    if branch a w q then
      let z₁ := push C z p w
      let z₂ := edit C q u d (p+1) a z₁
      let z₃ := edit C q u d (p+w) (a+2^d) z₂
      pull C z₃ p w
    else across C p a q u z

theorem stable_across : Stable p d z (across C p a q u z) := by
  unfold across;split
  · exact stable_stamp
  · exact Stable.refl

theorem stable_edit : Stable p d z (edit C q u d p a z) := by
  induction d generalizing p a z with
  | zero => exact stable_across
  | succ d ih =>
    simp only [edit]
    split
    · exact stable_push.trans (((ih (p:=p+1) (a:=a)).grow left).trans
        (((ih (p:=p+2*2^d) (a:=a+2^d)).grow right).trans stable_pull))
    · exact stable_across

theorem constant (e : branch a (2^d) q = false) (g : i ∈ region a d) :
    inside q i = inside q a := by
  rw [mem_region] at g
  simp [branch,cut] at e
  apply Bool.eq_iff_iff.mpr
  simp [inside]
  omega

theorem Packed.across (v : Packed C d p a z f) (e : branch a (2^d) q = false) :
    Packed C d p a (Seg.across C p a q u z) (modify C q u f) := by
  unfold Seg.across
  split
  · rename_i b
    apply (v.stamp (u:=u)).congr
    intro i h
    rw [modify,constant e h,ite_eq_left b]
    rfl
  · rename_i b
    apply v.congr
    intro i h
    rw [modify,constant e h,ite_eq_right b]

theorem Packed.edit (v : Packed C d p a z f) :
    Packed C d p a (Seg.edit C q u d p a z) (modify C q u f) := by
  induction d generalizing p a z f with
  | zero =>
    exact v.across (by simp [branch,cut])
  | succ d ih =>
    simp only [Seg.edit]
    split
    · obtain ⟨g,h⟩ := v.children
      have a₁ := ih g
      have a₂ := ih (h.other_left (stable_edit (a:=a) (C:=C) (q:=q) (u:=u)))
      exact (a₁.other_right stable_edit).pair a₂
    · rename_i e
      apply v.across
      rw [pow_succ',Bool.eq_false_iff]
      exact e

/-! The recursive machine receives width as an index and never computes the subtree as a whole. Each cut costs at most two paths. The left answer is passed to the right child. -/
abbrev Args (H E : Type) := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) × E × File H E
abbrev Acc (H E : Type) := Args H E × File H E × Bool

def args (p a w : ℕ) (q : ℕ × ℕ) (u : E) (z : File H E) : Args H E :=
  (((p,a),w),q,u,z)

def solo (C : Laws V H E) (x : Args H E) :=
  across C x.1.1.1 x.1.1.2 x.2.1 x.2.2.1 x.2.2.2

def start (C : Laws V H E) (x : Args H E) : ℕ × Acc H E :=
  if branch x.1.1.2 x.1.2 x.2.1
  then (2,x,push C x.2.2.2 x.1.1.1 x.1.2,true)
  else (0,x,solo C x,false)

def down (b : Acc H E) : Args H E :=
  let w := b.1.1.2
  let p := b.1.1.1.1
  let a := b.1.1.1.2
  let m := w/2
  args (if b.2.2 then p+1 else p+w) (if b.2.2 then a else a+m) m b.1.2.1 b.1.2.2.1 b.2.1

def done (C : Laws V H E) (b : Acc H E) : File H E :=
  if branch b.1.1.1.2 b.1.1.2 b.1.2.1 then pull C b.2.1 b.1.1.1.1 b.1.1.2 else b.2.1

def walk (C : Laws V H E) : FanFold (Args H E) (File H E) (Acc H E) where
  leaf := solo C
  enter := fun x => start C x.1
  request := down
  resume := fun x => (x.1.1,x.2,false)
  leave := done C
  before := fun _ => 1
  afterFee := fun _ => 1

def steps (q : ℕ × ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,a => if branch a (2*2^d) q then 5+steps q d a+steps q d (a+2^d) else 3

theorem walk_eval (C : Laws V H E) (q : ℕ × ℕ) (u : E) (z : File H E) (d p a : ℕ) :
    (walk C).visit d (args p a (2^d) q u z) = (edit C q u d p a z,steps q d a) := by
  induction d generalizing z p a with
  | zero => rfl
  | succ d ih =>
    rw [FanFold.visit,edit,steps,pow_succ']
    have m : 2*2^d/2 = 2^d := by omega
    cases e : branch a (2*2^d) q with
    | false =>
      simp only [walk,start,done,args,solo,e,Bool.false_eq_true,↓reduceIte,FanFold.follow]
    | true =>
      have left := ih (push C z p (2*2^d)) (p+1) a
      have right := ih (edit C q u d (p+1) a (push C z p (2*2^d))) (p+2*2^d) (a+2^d)
      dsimp only [walk,args,start] at left right
      simp only [walk,start,done,args,down,e,↓reduceIte,Bool.false_eq_true,
        FanFold.follow,m,left,right]
      exact Prod.ext rfl (by dsimp;omega)

end

/-! The initial constant tree is represented by the default cell of an array. Nonconstant initial values are installed with paid updates. -/
def blank (C : Laws V H E) : File H E := fun _ => (C.empty,C.unit)

theorem constant_image (x : V) : values a d (fun _ => x) = {x} := by
  ext t
  constructor
  · rintro ⟨i,_,rfl⟩
    exact rfl
  · rintro rfl
    exact ⟨a,mem_region.mpr ⟨le_rfl,Nat.lt_add_of_pos_right (by positivity)⟩,rfl⟩

theorem initial : Packed C d p a (blank C) (fun _ => C.seed) := by
  have u (a d p : ℕ) : C.holds (values a d (fun _ => C.seed)) (blank C p).1 := by
    rw [constant_image];exact C.base
  induction d generalizing p a with
  | zero => exact u a 0 p
  | succ d ih =>
    exact ⟨u a _ p,fun _ => C.seed,fun i _ => (C.neutral C.seed).symm,
      ih,ih⟩

end

/-! Constant-time transformations of a parent and its two children, with every read and write charged. -/
section
variable {F X V H E : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n k i j r s t c l : ℕ}
variable {C : Laws V H E} {x : I → X} {z : X → File H E} {u : X → E}
  {p a w d : X → ℕ} {q : X → ℕ × ℕ}

namespace Machine
variable (m : Machine F C)

include m

theorem fixed_stamp (v : Fixed F z) (i : Fixed F p) (t : Fixed F u) :
    Fixed F (fun x => stamp C (z x) (p x) (u x)) := by
  have r := v.get i
  exact v.put i (((t.pair r.fst).seq m.apply).pair ((t.pair r.snd).seq m.chain))

theorem fixed_push (v : Fixed F z) (i : Fixed F p) (l : Fixed F w) :
    Fixed F (fun x => push C (z x) (p x) (w x)) := by
  have t := (v.get i).snd
  exact m.fixed_stamp (m.fixed_stamp v (i.inc (.num 1)) t) (i.inc l) t

theorem fixed_pull (v : Fixed F z) (i : Fixed F p) (l : Fixed F w) :
    Fixed F (fun x => pull C (z x) (p x) (w x)) :=
  v.put i (((((v.get (i.inc (.num 1))).fst).pair
    (v.get (i.inc l)).fst).seq m.join).pair m.unit)

end Machine

/-! Classifying a segment and updating it without descent both use a fixed number of scalar operations. -/
theorem fixed_cut {i : X → ℕ} (e : Fixed F a) (g : Fixed F w) (l : Fixed F i) :
    Fixed F (fun x => cut (a x) (w x) (i x)) :=
  (e.lt l).both (l.lt (e.inc g))

theorem fixed_branch (e : Fixed F a) (g : Fixed F w) (l : Fixed F q) :
    Fixed F (fun x => branch (a x) (w x) (q x)) :=
  (fixed_cut e g l.fst).either (fixed_cut e g l.snd)

theorem fixed_inside (v : Fixed F q) (l : Fixed F a) :
    Fixed F (fun x => inside (q x) (a x)) :=
  (l.lt v.fst).neg.both (l.lt v.snd)

theorem Machine.fixed_across (m : Machine F C) (v : Fixed F p) (e : Fixed F a)
    (l : Fixed F q) (r : Fixed F u) (g : Fixed F z) :
    Fixed F (fun x => across C (p x) (a x) (q x) (u x) (z x)) :=
  (fixed_inside l e).branch (m.fixed_stamp g v r) g

/-! Compile all nonrecursive parts of the range update: testing endpoints, propagating pending actions, requesting children and rebuilding the parent summary. -/
namespace Machine
variable (m : Machine F C)

include m

theorem fixed_solo : Fixed F (solo C) := by
  have v := Fixed.var (F:=F) (X:=Args H E)
  exact m.fixed_across v.fst.fst.fst v.fst.fst.snd v.snd.fst v.snd.snd.fst v.snd.snd.snd

theorem fixed_start : Fixed F (start C) := by
  have v := Fixed.var (F:=F) (X:=Args H E)
  have a := m.fixed_push v.snd.snd.snd v.fst.fst.fst v.fst.snd
  exact (fixed_branch v.fst.fst.snd v.fst.snd v.snd.fst).branch
    ((Fixed.num 2).pair (v.pair (a.pair (Fixed.bit true))))
    ((Fixed.num 0).pair (v.pair (m.fixed_solo.pair (Fixed.bit false))))

theorem fixed_done : Fixed F (done C) := by
  have v := Fixed.var (F:=F) (X:=Acc H E)
  have z := v.fst
  exact (fixed_branch z.fst.fst.snd z.fst.snd z.snd.fst).branch
    (m.fixed_pull v.snd.fst z.fst.fst.fst z.fst.snd) v.snd.fst

omit m in
theorem fixed_down : Fixed F (down (H:=H) (E:=E)) := by
  have v := Fixed.var (F:=F) (X:=Acc H E)
  have t := v.fst.fst
  have g := v.snd.snd
  have w := t.snd.quot (Fixed.num 2)
  have a := g.branch (t.fst.fst.inc (Fixed.num 1)) (t.fst.fst.inc t.snd)
  have b := g.branch t.fst.snd (t.fst.snd.inc w)
  exact ((a.pair b).pair w).pair (v.fst.snd.fst.pair (v.fst.snd.snd.fst.pair v.snd.fst))

theorem ready : (walk C).Ready F := by
  have r := Fixed.var (F:=F) (X:=Acc H E × File H E)
  refine ⟨m.fixed_solo,?_,fixed_down,r.fst.fst.pair (r.snd.pair (.bit false)),?_⟩
  · exact (Fixed.left.seq m.fixed_start).paid id (fun _ => by simp [walk])
  · exact m.fixed_done.paid id (fun _ => by simp [walk])

end Machine

end

/-! Each boundary can cut at most one child at any depth. Counting the two endpoints separately also covers coincident or inverted endpoints. -/
section
variable {F X V H E : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j a r s t w c l d : ℕ}
variable {C : Laws V H E} {z y b : File H E} {f g : Mem V} {u v : E}
variable {q : ℕ × ℕ}

def mark (a w j : ℕ) : ℕ := if cut a w j then 1 else 0
def cuts (a w : ℕ) (q : ℕ × ℕ) := mark a w q.1 + mark a w q.2

theorem mark_add :
    mark a w j + mark (a+w) w j ≤ mark a (2*w) j := by
  simp only [mark,cut,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> omega

theorem cuts_split :
    cuts a w q + cuts (a+w) w q ≤ cuts a (2*w) q := by
  have t := mark_add (a:=a) (w:=w) (j:=q.1)
  have b := mark_add (a:=a) (w:=w) (j:=q.2)
  unfold cuts
  omega

theorem cuts_pos (u : branch a w q = true) : 1 ≤ cuts a w q := by
  unfold branch at u
  simp only [Bool.or_eq_true] at u
  rcases u with e|e <;> simp [cuts,mark,e]

theorem cuts_max : cuts a w q ≤ 2 := by unfold cuts mark;split_ifs <;> omega

theorem steps_cuts : steps q d a ≤ 3+8*d*cuts a (2^d) q := by
  induction d generalizing a with
  | zero => simp [steps]
  | succ d ih =>
    rw [steps,pow_succ']
    split
    · rename_i u
      have h := cuts_pos u
      have v := Nat.mul_le_mul_left (8*d) (cuts_split (a:=a) (w:=2^d) (q:=q))
      rw [Nat.mul_add] at v
      rw [Nat.mul_succ,Nat.add_mul]
      have l := ih (a:=a)
      have r := ih (a:=a+2^d)
      omega
    · omega

theorem steps_le : steps q d a ≤ 16*(d+1) := by
  have t := Nat.mul_le_mul_left (8*d) (cuts_max (a:=a) (w:=2^d) (q:=q))
  exact steps_cuts.trans (by omega)

end

/-! The cost of a range edit is bounded by a constant times the depth plus one. Width and depth are supplied together; consistency is a proof obligation, not a run-time exponentiation. -/
section
variable {F X V H E : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n k i j r s t c l : ℕ}
variable {C : Laws V H E} {x : I → X} {z : X → File H E} {u : X → E}
  {p a w d : X → ℕ} {q : X → ℕ × ℕ}

theorem Machine.edit_at (m : Machine F C) (e : I → Args H E) (d : I → ℕ)
    (h : ∀ i, (e i).1.2 = 2^d i) :
    Paid F (fun i => (e i,d i))
      (fun i => edit C (e i).2.1 (e i).2.2.1 (d i) (e i).1.1.1 (e i).1.1.2 (e i).2.2.2)
      (fun i => (d i:ℝ)+1) := by
  have u (i : I) : e i = args (e i).1.1.1 (e i).1.1.2 (2^d i) (e i).2.1 (e i).2.2.1
      (e i).2.2.2 := by rw [← h i];rfl
  have b (i : I) := walk_eval C (e i).2.1 (e i).2.2.1 (e i).2.2.2 (d i) (e i).1.1.1 (e i).1.1.2
  have k := m.ready.paid.pull (fun i => (e i,d i))
  apply (k.grow 16 ?_).congr
  · intro i
    have l := b i
    rw [← u] at l
    exact congrArg Prod.fst l
  · intro i
    have l := b i
    rw [← u] at l
    dsimp only
    rw [l]
    exact_mod_cast (steps_le (d:=d i) (a:=(e i).1.1.2) (q:=(e i).2.1))

theorem Machine.edit_paid (m : Machine F C) (v : Fixed F p) (l : Fixed F a) (r : Fixed F w)
    (g : Fixed F q) (y : Fixed F u) (b : Fixed F z) (s : Fixed F d)
    (e : ∀ i, w (x i) = 2^d (x i)) (t : ∀ i, (d (x i):ℝ)+1 ≤ T i) :
    Paid F x (fun i => edit C (q (x i)) (u (x i)) (d (x i)) (p (x i)) (a (x i)) (z (x i))) T := by
  have h : Budget T := fun i => (by simp : (1:ℝ) ≤ (d (x i):ℝ)+1).trans (t i)
  have pack := (((v.pair l).pair r).pair (g.pair (y.pair b))).pair s
  exact (pack.paid x h).seq ((m.edit_at
    (fun i => args (p (x i)) (a (x i)) (w (x i)) (q (x i)) (u (x i)) (z (x i)))
    (fun i => d (x i)) e).mono t)

/-! Charge one return-path operation per level of a point query. An old parent action is never lost when the descent is read-only. -/
theorem fixed_child : Fixed F (child (H:=H) (E:=E)) := by
  have t := Fixed.var (F:=F) (X:=Key H E)
  have p := t.fst.fst.fst
  have a := t.fst.fst.snd
  have w := t.fst.snd
  have h := w.quot (Fixed.num 2)
  exact (t.snd.fst.lt (a.inc h)).by_test
    ((((p.inc (.num 1)).pair a).pair h).pair t.snd)
    ((((p.inc w).pair (a.inc h)).pair h).pair t.snd)

theorem Machine.read_paid {i : X → ℕ} (m : Machine F C) (e : Fixed F d)
    (h : Fixed F p) (l : Fixed F a) (g : Fixed F w) (r : Fixed F i) (v : Fixed F z)
    (t : ∀ j, (d (x j):ℝ)+1 ≤ T j) :
    Paid F x (fun j => atLeaf C (d (x j)) (p (x j)) (a (x j)) (w (x j)) (i (x j)) (z (x j))) T := by
  have b : Budget T := fun j => (by simp : (1:ℝ) ≤ (d (x j):ℝ)+1).trans (t j)
  have k := Fixed.var (F:=F) (X:=Key H E)
  have u := Fixed.var (F:=F) (X:=Key H E × H)
  have f : Fixed F (tip (H:=H) (E:=E)) := (k.snd.snd.get k.fst.fst.fst).fst
  have j : Fixed F (mapUp C) :=
    (((u.fst.snd.snd.get u.fst.fst.fst.fst).snd).pair u.snd).seq m.apply
  have w' := StackFold.paid (U:=fun _ : Key H E => 1) (p:=fun _ => true)
    (fun _ => le_rfl) (fun _ => rfl) (f.paid id (fun _ => le_rfl))
    ((Fixed.bit true).paid id (fun _ => le_rfl)) (fixed_child.paid id (fun _ => le_rfl))
    (j.paid id (fun _ => le_rfl))
  let y := fun j => ((((p (x j),a (x j)),w (x j)),i (x j),z (x j)),d (x j))
  have step (n : ℕ) (u : Key H E) : StackFold.steps (fun _ => true) child n u = n := by
    induction n generalizing u <;> simp_all only [StackFold.steps,↓reduceIte]
  apply (((((h.pair l).pair g).pair (r.pair v)).pair e).paid x b).seq
  exact (w'.pull y).mono (fun j => by dsimp only [y,id];rw [step,mul_one];exact t j)

end

end NR53.Seg
