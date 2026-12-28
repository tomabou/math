import GMP.Near.Cell.Code

/-!
# Local chart and cut positions
-/

namespace GMP.Near.Cell

open GMP.Near.Micro GMP.Near.Bins GMP.Near.Fixed GMP.Queries.Digit

abbrev Chart := Shape × Short.Library × ℕ
abbrev Cut := ℕ × ℕ

def length (d : Chart) := Short.extent d.2.1 d.2.2
def label (d : Chart) (i : ℕ) := (Short.name d.2.1 d.2.2 i).1
def raw (d : Chart) (i : ℕ) := (Short.name d.2.1 d.2.2 i).2.1
def point (d : Chart) (i : ℕ) := (Short.name d.2.1 d.2.2 i).2.2
def ordered (d : Chart) := Short.key d.2.1 d.2.2

structure Proper (d : Chart) : Prop where
  exact : Exact d.1
  room : length d ≤ d.1.2
  localRank : ∀ i < length d, Small (length d) (point d i)
  sorted : ∀ t < 4, ∀ i j, i ≤ j → j < length d → ordered d t i ≤ ordered d t j
  original : ∀ i < length d, ∀ t < 4, ordered d t (axis (point d i) t) = axis (raw d i) t

variable {d : Chart} {i j t : ℕ} {c : Cut}

theorem Proper.build {y : Feed} {z : Depot} {b : ℕ}
    (g : Short.Charted y z d.2.1 b) (e : Exact d.1) (fit : b ≤ d.1.2)
    (owner : d.2.2 < owners (file z)) : Proper d :=
  ⟨e,(g.bound owner).trans fit,fun _ h _ a => (g.place owner h a).1,
    fun _ h _ _ x a => g.sort owner h x a,fun _ h _ a => g.select owner h a⟩

theorem Proper.low (g : Proper d) (hi : i < length d) : Small d.1.2 (point d i) :=
  fun _ h => (g.localRank _ hi _ h).trans_le g.room

def query (v : (Chart × Cut) × ℕ) :=
  decide (v.2 = 0) || (decide (v.2 ≤ length v.1.1) &&
    decide (ordered v.1.1 v.1.2.1 (v.2-1) < v.1.2.2))

def border (v : Chart × Cut) :=
  Geo.lift (v.1.1.1+1) (fun k => query (v,k))

def whereAt (v : Chart × Cut) :=
  if border v < v.1.1.2 then border v else v.1.1.2-1

def width (v : Chart × Cut) := v.1.1.1

def borderCode : Code width border :=
  Geo.liftCode (n := fun v : Chart × Cut => v.1.1.1+1)
    (by fixed_formula) ((Poly.param width).plus 1) (by fixed_formula)

def whereCode : Code width whereAt :=
  borderCode.after (g := fun z : (Chart × Cut) × ℕ => if z.2 < z.1.1.1.2 then z.2 else z.1.1.1.2-1)
    (by fixed_formula)

theorem Proper.where_lt (a : Proper d) (c : Cut) : whereAt (d,c) < d.1.2 := by
  have pos := a.exact.pos
  simp only [whereAt]
  split <;> omega

theorem Proper.bound (a : Proper d) (low : c.1 < 4) :
    Boundary (length d) (ordered d c.1) c.2 (border (d,c)) := by
  have b := tally_spec c.2 (a.sorted c.1 low)
  have limit := b.le.trans (a.room.trans_eq a.exact)
  have small := two_pos d.1.1
  have eq : border (d,c) = tally (length d) (ordered d c.1) c.2 := by
    apply Geo.lift_eq
    · simp only [pow_succ]; omega
    intro j
    simp only [query,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    by_cases hi : j = 0
    · simp [hi]
    by_cases hj : j ≤ length d
    · rw [← b.cut (j-1) (by omega)]
      omega
    have := b.le
    omega
  rw [eq]
  exact b

theorem Proper.value (a : Proper d) (hi : i < length d) (low : c.1 < 4) :
    axis (point d i) c.1 < border (d,c) ↔ axis (raw d i) c.1 < c.2 := by
  rw [(a.bound low).cut _ (a.localRank _ hi _ low),a.original _ hi _ low]

end GMP.Near.Cell

/-!
# A common set of marked intervals for all four axes

Mark every positive-height ancestor of the selected position,
whether or not the threshold lies strictly inside the interval.
This convention needs only one mask for the four coordinates.
A cold product has a constant correction pattern.
-/

namespace GMP.Near.Cell

open GMP.Near.Geo GMP.Near.Bins GMP.Near.Micro

def pivot (d : Chart) (c : Cuts) (j : ℕ) := whereAt (d,cut c d.2.2 j)
def Hot (d : Chart) (c : Cuts) (u : Block) :=
  0 < u.1 ∧ ∃ j < c.size, u.member (pivot d c j)

def Cold (d : Chart) (c : Cuts) (b : Box) :=
  ∀ t < 4, ¬Hot d c (axis b t)

def Alike (d : Chart) (c : Cuts) (i j : ℕ) :=
  ∀ k < c.size, let t := cut c d.2.2 k
    axis (raw d i) t.1 < t.2 ↔ axis (raw d j) t.1 < t.2

def marks (d : Chart) (c : Cuts) := c.size*d.1.1

def marked (d : Chart) (c : Cuts) (i : ℕ) :=
  above (pivot d c (i/d.1.1)) (i%d.1.1+1)

variable {d : Chart} {c e : Cuts} {b : Box} {u : Block} {i j k : ℕ} {t : Cut}

theorem Hot.later (h : Hot d c u) (a : Refines c e) : Hot d e u := by
  obtain ⟨pos,i,hi,inside⟩ := h
  obtain ⟨j,hj,eq⟩ := a _ i hi
  refine ⟨pos,j,hj,?_⟩
  rw [pivot,eq]
  exact inside

theorem Cold.before (h : Cold d e b) (a : Refines c e) : Cold d c b :=
  fun i hi x => h i hi (x.later a)

theorem Proper.crossed (g : Proper d) (hi : i < length d) (hj : j < length d)
    (x : rank (point d i) b) (y : rank (point d j) b)
    (hk : k < c.size) (s : cut c d.2.2 k = t) (low : t.1 < 4)
    (lt : axis (raw d i) t.1 < t.2) (ge : ¬axis (raw d j) t.1 < t.2) :
    Hot d c (axis b t.1) := by
  let u := axis b t.1
  let a := axis (point d i) t.1
  let z := axis (point d j) t.1
  have ai : u.member a := x _ low
  have zi : u.member z := y _ low
  have l : a < border (d,t) := (g.value hi low).mpr lt
  have r : border (d,t) ≤ z := Nat.le_of_not_lt (mt (g.value hj low).mp ge)
  have cap : z < d.1.2 := g.low hj _ low
  refine ⟨?_,k,hk,?_⟩
  · apply Nat.pos_of_ne_zero
    intro zero
    have eq : a = z := ((at_bottom zero).mp ai).trans ((at_bottom zero).mp zi).symm
    omega
  have eq : pivot d c k = border (d,t) := by
    rw [pivot,s]
    exact ite_eq_left (r.trans_lt cap)
  rw [eq]
  exact ⟨ai.1.trans l.le,r.trans_lt zi.2⟩

theorem Cold.alike (x : Cold d c b) (g : Proper d)
    (low : ∀ k < c.size, (cut c d.2.2 k).1 < 4)
    (hi : i < length d) (hj : j < length d)
    (a : rank (point d i) b) (z : rank (point d j) b) : Alike d c i j := by
  intro k hk
  exact ⟨fun lt => Classical.byContradiction (fun ge => x _ (low k hk)
      (g.crossed hi hj a z hk rfl (low k hk) lt ge)),
    fun lt => Classical.byContradiction (fun ge => x _ (low k hk)
      (g.crossed hj hi z a hk rfl (low k hk) lt ge))⟩

theorem annotated (g : Proper d) (hi : i < marks d c) :
    Full d.1 (marked d c i) ∧ Hot d c (marked d c i) := by
  have pos : 0 < d.1.1 := Nat.pos_of_ne_zero (fun eq => by simp [marks,eq] at hi)
  exact ⟨g.exact.above (g.where_lt _) (Nat.mod_lt _ pos),Nat.succ_pos _,
    i/d.1.1,(Nat.div_lt_iff_lt_mul pos).mpr hi,above_mem _ _⟩

theorem Hot.enumerated (x : Hot d c u) (a : Full d.1 u) :
    ∃ i < marks d c, marked d c i = u := by
  obtain ⟨p,j,hj,m⟩ := x
  have lt : u.1-1 < d.1.1 := (Nat.sub_lt p (by decide : 0 < 1)).trans_le a.1
  refine ⟨j*d.1.1+(u.1-1),Guide.code_lt lt hj,?_⟩
  rw [marked,Guide.code_div _ lt,Guide.code_mod _ lt,Nat.sub_add_cancel p]
  exact above_eq m

end GMP.Near.Cell

/-!
# Candidate products at a numerical epoch

Every point belongs to a cold candidate product. Extra products
and repetitions are allowed since the individual representative
test is exact.
-/

namespace GMP.Near.Cell

open GMP.Near.Geo GMP.Near.Bins

def arity (d : Chart) (c : Cuts) := marks d c + marks d c + 1

def candidate (d : Chart) (c : Cuts) (i : ℕ) :=
  if i < marks d c then (marked d c i).left
  else if i < marks d c + marks d c then (marked d c (i-marks d c)).right
  else root d.1

def amount (d : Chart) (c : Cuts) := fourth (arity d c)
def product (d : Chart) (c : Cuts) (i : ℕ) :=
  each (candidate d c) (parts (arity d c) i)

variable {d : Chart} {c : Cuts} {b : Box} {u : Block} {i j k : ℕ}

theorem arity_pos (d : Chart) (c : Cuts) : 0 < arity d c := Nat.succ_pos _

theorem valid_candidate (g : Proper d) (c : Cuts) (i : ℕ) :
    Full d.1 (candidate d c i) := by
  unfold candidate
  split
  next lt =>
    obtain ⟨full,hot⟩ := annotated g lt
    exact (full.children hot.1).1
  split
  next lt =>
    obtain ⟨full,hot⟩ := annotated (c := c) g (show i-marks d c < marks d c by omega)
    exact (full.children hot.1).2
  exact g.exact.top

theorem valid_product (g : Proper d) (c : Cuts) (i : ℕ) :
    Valid d.1 (product d c i) := by
  intro j _
  rw [product,at_each]
  exact valid_candidate g _ _

def Offered (d : Chart) (c : Cuts) (u : Block) :=
  ∃ i < arity d c, candidate d c i = u

theorem children_offered (a : Full d.1 u) (x : Hot d c u) :
    Offered d c u.left ∧ Offered d c u.right := by
  obtain ⟨j,lt,rfl⟩ := x.enumerated a
  refine ⟨⟨j,by unfold arity; omega,?_⟩,⟨marks d c+j,by unfold arity; omega,?_⟩⟩
  · rw [candidate,ite_eq_left lt]
  rw [candidate,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
    ite_eq_left (Nat.add_lt_add_left lt _),Nat.add_sub_cancel_left]

theorem cold_below (a : Full d.1 u) (x : Offered d c u) (inside : u.member i) :
    ∃ v, Offered d c v ∧ v.member i ∧ ¬Hot d c v := by
  induction h : u.1 generalizing u with
  | zero => exact ⟨u,x,inside,fun marked => (Nat.ne_of_gt marked.1) h⟩
  | succ l ih =>
    by_cases hot : Hot d c u
    · obtain ⟨cl,cr⟩ := a.children hot.1
      obtain ⟨ol,orr⟩ := children_offered a hot
      rcases (Block.union hot.1 i).mp inside with left|right
      · exact ih cl ol left (by rw [left_height,h,Nat.add_sub_cancel])
      exact ih cr orr right (by rw [right_height,h,Nat.add_sub_cancel])
    exact ⟨u,x,inside,hot⟩

theorem cover (g : Proper d) (c : Cuts) (hi : i < length d) :
    ∃ j < amount d c, rank (point d i) (product d c j) ∧ Cold d c (product d c j) := by
  have top : Offered d c (root d.1) := by
    refine ⟨marks d c + marks d c,Nat.lt_succ_self _,?_⟩
    rw [candidate,ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
      ite_eq_right (Nat.lt_irrefl _)]
  have reach (t : ℕ) : ∃ j < arity d c, t < 4 →
      (candidate d c j).member (axis (point d i) t) ∧ ¬Hot d c (candidate d c j) := by
    by_cases ht : t < 4
    · obtain ⟨u,⟨j,hj,rfl⟩,inside,cold⟩ :=
        cold_below g.exact.top top (g.exact.inside (g.low hi _ ht))
      exact ⟨j,hj,fun _ => ⟨inside,cold⟩⟩
    exact ⟨0,arity_pos _ _,fun h => (ht h).elim⟩
  choose f hf yes using reach
  have limit : Small (arity d c) (allFour f) := by
    intro t ht
    rw [at_four _ ht]
    exact hf t
  have cell (t : ℕ) (ht : t < 4) :
      axis (product d c (code (arity d c) (allFour f))) t = candidate d c (f t) := by
    rw [product,parts_code limit,at_each,at_four _ ht]
  refine ⟨_,code_lt limit,?_,?_⟩
  · intro t ht; rw [cell _ ht]; exact (yes _ ht).1
  intro t ht; rw [cell _ ht]; exact (yes _ ht).2

end GMP.Near.Cell

namespace GMP.Near.Cell.Mark

open GMP.Near.Geo GMP.Near.Micro GMP.Near.Fixed GMP.Cost GMP.Near.Bins GMP.Queries.Digit

abbrev Input := Chart × Cuts
abbrev Visit := Input × ℕ

def height (x : Input) := x.1.1.1
def width (v : Visit) := height v.1

def question (v : Visit) := cut v.1.2 v.1.1.2.2 (v.2 / width v)

def level (v : Visit) := if width v = 0 then 0 else v.2 % width v + 1

def target (v : Visit) := above (whereAt (v.1.1,question v)) (level v)

def pivotCode : Code width (fun v => whereAt (v.1.1,question v)) := by
  have pre : Move Bit (fun v : Visit × Cut => ((v.1.1.2,v.1.2),v.1.1.1,v.2)) := by
    certify_cost
  have post : Move Bit (fun z : (Cuts × ℕ) × Chart × Cut => (((z.2.1,z.1.1),z.1.2),z.2.2)) := by
    certify_cost
  let arg : Code width question := Code.fixed _ (by fixed_formula)
  exact arg.bind (Geo.focus whereCode pre post (fun _ => rfl) (fun _ => le_rfl))

theorem small_level : Poly width level := by
  refine (Poly.param _).mono ?_
  intro z
  unfold level
  split
  · exact Nat.zero_le _
  next ne => exact Nat.mod_lt _ (Nat.pos_of_ne_zero ne)

def targetCode : Code width target :=
  (Code.fixed _ (f := level) (by fixed_formula)).both
    (pivotCode.div (Geo.powerCode (by fixed_formula) small_level))

theorem target_eq {d : Chart} {c : Cuts} {i : ℕ} (hi : i < marks d c) :
    target ((d,c),i) = marked d c i := by
  have pos : d.1.1 ≠ 0 := fun eq => by simp [marks,eq] at hi
  have eq : level ((d,c),i) = i%d.1.1+1 := ite_eq_right pos
  rw [target,eq]
  rfl

def base (x : Visit) :=
  let m := marks x.1.1 x.1.2
  if x.2 < m then x.2 else x.2-m

def adjust (x : Visit × Block) :=
  let m := marks x.1.1.1 x.1.1.2
  if x.1.2 < m then x.2.left
  else if x.1.2 < m+m then x.2.right
  else root x.1.1.1.1

def select (v : Visit) := candidate v.1.1 v.1.2 v.2

def nest {Y : Type} {f : Visit → Y} (code : Code width f) (p : Visit → ℕ)
    (a : Formula Bit p) : Code width (fun z => f (z.1,p z)) := by
  have pre : Move Bit (fun v : Visit × ℕ => (v.1.2,v.1.1,v.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × Visit => ((v.2.1,v.1),v.2.2)) := by certify_cost
  exact (Code.fixed width a).bind (Geo.focus code pre post (fun _ => rfl) (fun _ => le_rfl))

def selectCode : Code width select := by
  refine ((nest targetCode base (by fixed_formula)).after
    (g := adjust) (by fixed_formula)).cast ?_
  rintro ⟨⟨d,c⟩,i⟩
  simp only [adjust,base,select,candidate]
  by_cases hi : i < marks d c
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,target_eq hi]
  simp only [ite_eq_right hi]
  by_cases lt : i < marks d c+marks d c
  · rw [target_eq (by omega : i-marks d c < marks d c)]
  rw [ite_eq_right lt,ite_eq_right lt]

def digit (k : ℕ) (x : Visit) := axis (parts (arity x.1.1 x.1.2) x.2) k
def pick (k : ℕ) := nest selectCode (digit k) (by fixed_formula)

def chosen (x : Visit) := product x.1.1 x.1.2 x.2
def chosenCode : Code width chosen := (pick 0).both ((pick 1).both ((pick 2).both (pick 3)))

end GMP.Near.Cell.Mark

/-!
# One sparse mask per owner

Each mark consists of one sparse write. The number of iterations
is exactly the number of supplied thresholds times the height.
-/

namespace GMP.Near.Cell

open GMP.Cost GMP.Near.Micro GMP.Near.Geo GMP.Near.Bins GMP.Near.Fixed
  GMP.Queries.Digit GMP.Reduction.ArrayCode

def warm (v : Shape) (p : Sparse) (u : Block) :=
  let i := address v u
  decide (Geo.read (p,i) ≠ 0)

def cool (v : Shape) (p : Sparse) (b : Box) :=
  !warm v p b.1 && !warm v p b.2.1 && !warm v p b.2.2.1 && !warm v p b.2.2.2

def Masked (d : Chart) (c : Cuts) (p : Sparse) :=
  ∀ u, Full d.1 u → (warm d.1 p u = true ↔ Hot d c u)

variable {d : Chart} {c : Cuts} {p : Sparse} {b : Box}

theorem Masked.cold (m : Masked d c p) (a : Valid d.1 b) :
    cool d.1 p b = true ↔ Cold d c b := by
  simp only [cool,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true]
  have x : warm d.1 p b.1 = true ↔ Hot d c b.1 := m _ (a 0 (by decide))
  have y : warm d.1 p b.2.1 = true ↔ Hot d c b.2.1 := m _ (a 1 (by decide))
  have z : warm d.1 p b.2.2.1 = true ↔ Hot d c b.2.2.1 := m _ (a 2 (by decide))
  have w : warm d.1 p b.2.2.2 = true ↔ Hot d c b.2.2.2 := m _ (a 3 (by decide))
  rw [x,y,z,w]
  constructor
  · rintro ⟨⟨⟨p,q⟩,r⟩,s⟩ i hi
    interval_cases i
    · exact p
    · exact q
    · exact r
    exact s
  exact fun h => ⟨⟨⟨h 0 (by decide),h 1 (by decide)⟩,h 2 (by decide)⟩,h 3 (by decide)⟩

namespace Mark

def total (x : Input) := marks x.1 x.2
def location (v : Visit × Sparse) := (address v.1.1.1.1 (target v.1),1)
def applyMark (v : Visit × Sparse) := put v.2 (location v).1 (location v).2
def capacity (x : Input) := axisSize x.1.1

def work : Edit width applyMark :=
  Edit.write ((targetCode.left Sparse).after
    (g := fun v : (Visit × Sparse) × Block => (address v.1.1.1.1.1 v.2,1))
    (by fixed_formula))

def init := spareCode height (f := capacity) (by fixed_formula)
def amountCode : Code height total := Code.fixed _ (by fixed_formula)

def run (x : Input) := Cost.bind (init.run x) fun p => Edit.acted amountCode work (x,p)

theorem checked : Checked Bit (fun x => keep x (run x)) :=
  .pipe init.checked (Edit.checkedActed amountCode work)

structure Seen (d : Chart) (c : Cuts) (n : ℕ) (p : Sparse) : Prop where
  size : p.size = axisSize d.1
  hit : ∀ u, Full d.1 u → (warm d.1 p u = true ↔ ∃ i < n, marked d c i = u)

theorem Seen.start (d : Chart) (c : Cuts) :
    Seen d c 0 (Geo.blank (axisSize d.1)) := by
  refine ⟨rfl,?_⟩
  intro u _
  simp [warm]

theorem Seen.next {i : ℕ} (a : Proper d) (h : Seen d c i p) (hi : i < marks d c) :
    Seen d c (i+1) (applyMark (((d,c),i),p)) := by
  have yes := (annotated a hi).1
  have fit := yes.small.trans_eq h.size.symm
  refine ⟨(put_size _ _ _).trans h.size,?_⟩
  intro u full
  have old := h.hit _ full
  simp only [applyMark,location,target_eq hi,warm,put_read fit,decide_eq_true_eq] at old ⊢
  by_cases eq : marked d c i = u
  · subst u
    rw [ite_eq_left rfl]
    exact iff_of_true (by decide) ⟨i,Nat.lt_succ_self _,rfl⟩
  have diff : address d.1 (marked d c i) ≠ address d.1 u := fun e =>
    eq (yes.recover.symm.trans ((congrArg (decode d.1) e).trans full.recover))
  rw [ite_eq_right diff,old]
  constructor
  · rintro ⟨j,lt,e⟩
    exact ⟨j,Nat.lt_succ_of_lt lt,e⟩
  rintro ⟨j,lt,e⟩
  have ne : j ≠ i := by rintro rfl; exact eq e
  exact ⟨j,by omega,e⟩

theorem spec (a : Proper d) (c : Cuts) : Masked d c (run (d,c)).1 := by
  have endState := sweep_spec (n := marks d c) (g := fun i p => applyMark (((d,c),i),p))
    (Seen d c) (Seen.start d c) (fun _ lt _ h => h.next a lt)
  intro u full
  rw [run,Cost.bind_val,init.value,Edit.acted_eq amountCode work ((d,c),Geo.blank (capacity (d,c)))]
  simp only [capacity,total]
  rw [endState.hit u full]
  constructor
  · rintro ⟨i,lt,rfl⟩
    exact (annotated a lt).2
  exact fun hot => hot.enumerated full

end Mark
end GMP.Near.Cell

namespace GMP.Near.Cell

open GMP.Cost GMP.Near.Micro GMP.Near.Geo GMP.Near.Bins GMP.Near.Fixed
  GMP.Queries.Digit GMP.Reduction.ArrayCode

def warmTest (v : Shape × Sparse × Block) := warm v.1 v.2.1 v.2.2
def warmFormula : Formula Bit warmTest := by
  let f : Formula Bit (fun v : Shape × Sparse × Block =>
      let i := address v.1 v.2.2
      !(decide (Geo.read (v.2.1,i) = 0))) := by fixed_formula [Geo.readFormula]
  refine ⟨f.run,f.check,fun v => (f.value v).trans ?_⟩
  simp [warmTest,warm]

def coldTest (v : Shape × Sparse × Box) :=
  !warmTest (v.1,v.2.1,v.2.2.1) && !warmTest (v.1,v.2.1,v.2.2.2.1) &&
    !warmTest (v.1,v.2.1,v.2.2.2.2.1) && !warmTest (v.1,v.2.1,v.2.2.2.2.2)

def coldFormula : Formula Bit coldTest := by fixed_formula [warmFormula]

namespace Mark

theorem time : ∃ P, Poly id P ∧ ∀ x, (run x).2 ≤ P (height x)*(total x+1) := by
  obtain ⟨D,pd,paid⟩ := Edit.acted_price amountCode work
  obtain ⟨a,b,h⟩ := (init.time.add pd).plus 1
  refine ⟨fun n => a*(n+1)^b,⟨a,b,fun _ => le_rfl⟩,?_⟩
  intro x
  have p := paid (x,(init.run x).1)
  have low : (init.run x).2+D x+1 ≤ a*(height x+1)^b := h x
  have r := Nat.mul_le_mul_right (total x)
    (show D x ≤ a*(height x+1)^b by omega)
  change (run x).2 ≤ a*(height x+1)^b*(total x+1)
  rw [run,Cost.bind_cost,Nat.mul_succ]
  change (Edit.acted amountCode work (x,(init.run x).1)).2 ≤ D x*(total x+1) at p
  rw [Nat.mul_succ] at p
  omega

theorem arity_le (d : Chart) (c : Cuts) :
    arity d c ≤ (c.size+1)*(2*d.1.1+1) := by
  unfold arity marks
  rw [Nat.succ_mul,Nat.mul_add c.size,Nat.mul_one,Nat.mul_left_comm]
  omega

theorem amount_le (d : Chart) (c : Cuts) :
    amount d c ≤ (c.size+1)^4*(2*d.1.1+1)^4 := by
  rw [amount,fourth_eq,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (arity_le _ _) _

end Mark
end GMP.Near.Cell
