import GMP.Near.Geo.Observe

/-!
# Enumerating candidate rows of the geometric dictionary

At one level a bit of the insertion count determines whether
the most recent complete block is part of the canonical cover.
Each test considers one tuple of coordinate levels of this block.
-/

namespace GMP.Near.Geo.Select

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {E : Type}

abbrev Job (E : Type) := Sorted × E × Array ℕ
abbrev Iter (E : Type) := Job E × ℕ
abbrev Part := Bool × Block × ℕ

def span (v : Dim) := (v.h+1)*v.lists

def level (v : Dim) (i : ℕ) := i/v.lists
def trial (v : Dim) (i : ℕ) := i%v.lists

def scale (x : Iter E) := weightOf x.1

def capped (x : Iter E) :=
  let h := level x.1.1.1.1 x.2
  if h ≤ x.1.1.1.1.h then h else x.1.1.1.1.h

def form (x : Iter E × ℕ) : Part :=
  let i := x.1.2
  let v := x.1.1.1.1.1
  let b := (size x.1.1.1.1)/x.2
  (decide (b%2=1),(level v i,b-1),trial v i)

def part (x : Iter E) := form (x,2^capped x)

def atGoal (x : Iter E) := Product.goal (x.1.1,(part x).2.1,(part x).2.2,x.1.2.2)

def announce (x : Iter E × Part × ℕ) :=
  (x.2.1.1,x.1.1.1.1.1.row x.2.1.2.1 x.2.1.2.2 x.2.2)

def instruction (x : Iter E) := announce (x,part x,atGoal x)

def partCode : Code scale (part (E := E)) := by
  have low : Poly scale (capped (E := E)) := by
    apply (Poly.param _).mono
    intro x
    simp only [capped,scale,weightOf,Dim.work]
    split <;> omega
  exact (powerCode (by fixed_formula) low).after (g := form) (by fixed_formula)

def atGoalCode : Code scale (atGoal (E := E)) := by
  have pre : Move Bit (fun x : Iter E × Part =>
      ((x.1.1.2.1,x.1.2,x.2.1),x.1.1.1,x.2.2.1,x.2.2.2,x.1.1.2.2)) := by certify_cost
  have post : Move Bit (fun x : (E × ℕ × Bool) × Product.Job (Array ℕ) =>
      (((x.2.1,x.1.1,x.2.2.2.2),x.1.2.1),x.1.2.2,x.2.2.1,x.2.2.2.1)) := by certify_cost
  exact partCode.bind (focus Product.goalCode pre post (fun _ => rfl) (fun _ => le_rfl))

def code : Code scale (instruction (E := E)) :=
  (partCode.both atGoalCode).after (g := announce) (by fixed_formula)

theorem count_bound (v : Dim) : span v ≤ (v.work+1)*v.work := by
  apply Nat.mul_le_mul <;> unfold Dim.work <;> omega

theorem split_lt {v : Dim} {i : ℕ} (hi : i < span v) :
    level v i ≤ v.h ∧ trial v i < v.lists := by
  have p : 0 < v.lists := Nat.pos_of_ne_zero (fun e => by simp [span,e] at hi)
  exact ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr hi),Nat.mod_lt i p⟩

def block (d : Data) (i : ℕ) := Block.recent (size d) (level d.1 i)
abbrev used (d : Data) (i : ℕ) := size d / 2^(level d.1 i) % 2 = 1

theorem part_eq {x : Job E} {i : ℕ} (hi : i < span x.1.1.1) :
    part (x,i) = (decide (used x.1.1 i),block x.1.1 i,trial x.1.1.1 i) := by
  have eq : capped (x,i) = level x.1.1.1 i := ite_eq_left (split_lt hi).1
  rw [part,eq]
  rfl

theorem rowOK {d : Data} {i : ℕ} (g : Good d) (hi : i < span d.1)
    (on : used d i) : RowOK d (block d i) (trial d.1 i) :=
  ⟨g,Block.picked (split_lt hi).1 on,(split_lt hi).2⟩

theorem instruction_eq {x : Job E} {i : ℕ} (g : Indexed x.1 (size x.1.1))
    (hi : i < span x.1.1.1) (on : used x.1.1 i) :
    instruction (x,i) = (true,foundRow x.1.1 x.2.2 (block x.1.1 i) (trial x.1.1.1 i)) := by
  have b := rowOK g.toGood hi on
  have lu := g.complete _ b.done
  simp only [instruction,atGoal,announce,part_eq hi,Product.goal_eq lu b.done.1,
    decide_eq_true on,foundRow]

end GMP.Near.Geo.Select

namespace GMP.Near.Geo.Select

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev State := Sparse × ℕ
abbrev Tick (E : Type) := Iter E × State
abbrev Call (E : Type) := Tick E × Bool × ℕ

variable {E : Type} (g : Observer E)

def invoke (g : Observer E) (v : Call E) :=
  Probe.seek g ((v.1.1.1.2.1,v.1.1.1.1.1,v.2.2),v.1.2.1)

theorem checkedInvoke : Checked Bit (fun v => keep v.1.1 (invoke g v)) := by
  have pre : Move Bit (fun v : Call E =>
      ((v.1.1.1.1.2,v.1.1.1.2.2,v.1.1.2),(v.1.1.1.2.1,v.1.1.1.1.1,v.2.2),v.1.2.1)) := by
    certify_cost
  have post : Move Bit (fun v : (Sparse × Array ℕ × ℕ) × Probe.Env E × State =>
      ((((v.2.1.2.1,v.1.1),v.2.1.1,v.1.2.1),v.1.2.2),v.2.2)) := by certify_cost
  exact .output (.input pre (.frame (Probe.checkedSeek g))) post

def gate (g : Observer E) (v : Call E) :=
  branch (Cost.eq v.1.2.2 0) (fun _ => invoke g v) (fun _ => ret v.1.2)

def dispatch (g : Observer E) (v : Call E) :=
  branch (ret v.2.1) (fun _ => gate g v) (fun _ => ret v.1.2)

theorem checkedGate : Checked Bit (fun v => keep v.1.1 (gate g v)) :=
  branchKeep (e := fun v : Call E => v.1.1) (y := invoke g) (z := fun v => ret v.1.2)
    (.idx .eq (.snd (.snd (.fst .arg))) (.lit .index 0)) (checkedInvoke g) (.value .fst)

theorem checkedDispatch : Checked Bit (fun v => keep v.1.1 (dispatch g v)) :=
  branchKeep (e := fun v : Call E => v.1.1) (y := gate g) (z := fun v => ret v.1.2)
    (.value .bit (.fst (.snd .arg))) (checkedGate g) (.value .fst)

def tick (g : Observer E) (x : Tick E) :=
  Cost.bind (code.run x.1) fun v => dispatch g (x,v)

theorem checkedTick : Checked Bit (fun x => keep x.1 (tick g x)) :=
  .pipe (checkedLeft code.checked) (checkedDispatch g)

def count (x : Job E) := span x.1.1.1
def countFormula : Formula Bit (count (E := E)) := by fixed_formula

def run (g : Observer E) (x : Job E × Sparse) :=
  Cost.bind (countFormula.run x.1) fun n =>
    loop n (fun i s => tick g ((x.1,i),s)) (x.2,0)

theorem checked : Checked Bit (fun z => keep z.1 (run g z)) := by
  have pre : Move Bit (fun v : ℕ × (Job E × ℕ) × State =>
      (v.2.1.2,(v.2.1.1,v.1),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × (Job E × ℕ) × State =>
      ((v.2.1.1,v.1),v.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame (checkedTick g))) post
  have enter : Move Bit (fun v : (Job E × Sparse) × ℕ =>
      ((v.1.1,v.1.2,(0 : ℕ)),v.2)) := by certify_cost
  exact letKeep (e := Prod.fst) (Formula.focus (.fst .arg) countFormula).check
    (.input enter (checkedDynamic (body := fun x i s => tick g ((x,i),s)) it))

end GMP.Near.Geo.Select

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E : Type} (g : Observer E)

abbrev Request (E : Type) := E × Array ℕ

def ask (g : Observer E) (v : Request E × Shelf) : Run (Shelf × ℕ) :=
  let r := Select.run g ((v.2.1,v.1),v.2.2)
  (((v.2.1,r.1.1),r.1.2),r.2)

theorem checkedAsk : Checked Bit (fun v => keep v.1 (ask g v)) := by
  have pre : Move Bit (fun v : Request E × Shelf => ((v.2.1,v.1),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : Select.Job E × Select.State =>
      (v.1.2,(v.1.1,v.2.1),v.2.2)) := by certify_cost
  exact .output (.input pre (Select.checked g)) post

end GMP.Near.Geo

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro

variable {d : Data} {V : Live} {q : Array ℕ}

def Found (T : Test d V q) (r : ℕ) :=
  (r ≠ 0 → T.result r) ∧
    (r = 0 → ∀ j < size d, V (tag d j) → ¬T.accepts j)

namespace Select

def applies (d : Data) (q : Array ℕ) (i : ℕ) :=
  InRow d q (block d i) (trial d.1 i)

def Seen (d : Data) (q : Array ℕ) (m j : ℕ) := ∃ i < m, used d i ∧ applies d q i j

variable {m j r : ℕ} {T : Test d V q}

theorem covers (ok : Good d) (hj : j < size d) : Seen d q (span d.1) j := by
  obtain ⟨h,low,on,inside⟩ := Block.cover (ok.room.trans_eq ok.limit) hj
  have cu := Block.picked low on
  obtain ⟨t,lt,eq⟩ := location_cover (q := q) ok cu inside
  refine ⟨h*d.1.lists+t,Guide.code_lt lt (Nat.lt_succ_of_le low),?_⟩
  simp only [applies,block,used,level,trial,Guide.code_div _ lt,Guide.code_mod _ lt]
  exact ⟨on,inside,eq⟩

theorem start (T : Test d V q) : Answer T (Seen d q 0) 0 :=
  ⟨fun h => (h rfl).elim,fun _ _ _ h => (Nat.not_lt_zero _ h.choose_spec.1).elim⟩

theorem stop (ok : Good d) (a : Answer T (Seen d q (span d.1)) r) : Found T r :=
  ⟨a.1,fun h _ hj => a.2 h _ hj (covers ok hj)⟩

theorem disabled (x : Answer T (Seen d q m) r) (off : ¬used d m) :
    Answer T (Seen d q (m+1)) r := by
  refine ⟨x.1,fun zero j hj seen => x.2 zero j hj ?_⟩
  obtain ⟨i,hi,on,a⟩ := seen
  have ne : i ≠ m := by rintro rfl; exact off on
  exact ⟨i,by omega,on,a⟩

theorem retained (x : Answer T (Seen d q m) r) (hit : r ≠ 0) :
    Answer T (Seen d q (m+1)) r :=
  ⟨x.1,fun zero => (hit zero).elim⟩

theorem checked_more (x : Answer T (Seen d q m) 0) (y : Answer T (applies d q m) r) :
    Answer T (Seen d q (m+1)) r := by
  refine ⟨y.1,?_⟩
  rintro zero j hj ⟨i,hi,on,z⟩
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
  · exact y.2 zero j hj z
  exact x.2 rfl j hj ⟨i,lt,on,z⟩

end Select

theorem paid_loop {S : Type} {I : S → ℕ → Prop} {P : ℕ → ℕ → Prop}
    {n k a r : ℕ} {s : S} {f : ℕ → S × ℕ → Run (S × ℕ)}
    (initial : I s r) (init : P 0 0)
    (next : ∀ i < n, ∀ p j u, I p u → P i j → Paid I (P (i+1)) k u a (f i (p,j))) :
    Paid I (P n) k r (n*(a+2)+1) (loop n f (s,0)) := by
  induction n with
  | zero =>
    rw [loop_zero]
    exact ⟨r,le_rfl,initial,init,by simp [Nat.add_comm]⟩
  | succ n ih =>
    obtain ⟨u,h,g,hit,c⟩ := ih (fun i lt => next i (Nat.lt_succ_of_lt lt))
    obtain ⟨t,lt,ok,z,cost⟩ := next n (Nat.lt_succ_self n) _ _ _ g hit
    simp only [Prod.mk.eta] at cost
    simp only [loop_succ,Paid,Nat.succ_mul]
    exact ⟨t,lt.trans h,ok,z,by omega⟩

end GMP.Near.Geo

namespace GMP.Near.Geo.Select

open GMP.Cost GMP.Near.Micro

variable {E : Type} {g : Observer E} {V : Live} {b c r i j a : ℕ}
    {x : Job E} {p : Sparse} {T : Test x.1.1 V x.2.2}

theorem tick_paused (hi : i < count x) (off : ¬used x.1.1 i) :
    tick g ((x,i),p,j) = ((p,j),(code.run (x,i)).2+1+1) := by
  have eq : (instruction (x,i)).1 = false := by
    simp only [instruction,announce,part_eq hi,decide_eq_false off]
  simp only [tick,Cost.bind,code.value,dispatch,branch,eq,Bool.false_eq_true,ite_false,ret]

theorem tick_done (ix : Indexed x.1 (size x.1.1)) (hi : i < count x)
    (on : used x.1.1 i) (positive : j ≠ 0) :
    tick g ((x,i),p,j) = ((p,j),(code.run (x,i)).2+3+1) := by
  simp only [tick,Cost.bind,code.value,dispatch,branch,instruction_eq ix hi on,ite_true,
    gate,Cost.eq,decide_eq_true_eq,ite_eq_right positive,ret]

def launch (g : Observer E) (x : Job E) (i : ℕ) (p : Sparse) :=
  Probe.seek g (Probe.command x.2.1 x.1 x.2.2 (block x.1.1 i) (trial x.1.1.1 i),p)

theorem tick_launch (ix : Indexed x.1 (size x.1.1)) (hi : i < count x) (on : used x.1.1 i) :
    tick g ((x,i),p,0) =
      ((launch g x i p).1,(code.run (x,i)).2+(0+(1+(launch g x i p).2+1)+1)+1) := by
  simp only [tick,Cost.bind,code.value,dispatch,branch,instruction_eq ix hi on,ite_true,
    gate,Cost.eq,decide_eq_true_eq,ret,invoke,launch,Probe.command]

theorem tick_paid (h : Probe.Bounds E b) (law : Evaluates T g x.2.1 c)
    (hi : i < count x) (cost : (code.run (x,i)).2 ≤ a)
    (valid : Probe.guard x.1 V p r) (old : Answer T (Seen x.1.1 x.2.2 i) j) :
    Paid (Probe.guard x.1 V) (Answer T (Seen x.1.1 x.2.2 (i+1))) (Probe.rate b c) r
      (a+Probe.rate b c+b+5) (tick g ((x,i),p,j)) := by
  have ix : Indexed x.1 (size x.1.1) := valid.indexed
  by_cases on : used x.1.1 i
  · by_cases zero : j = 0
    · subst j
      have active := rowOK ix.toGood hi on
      have paid : Paid (Probe.guard x.1 V) (Answer T (applies x.1.1 x.2.2 i)) (Probe.rate b c) r
          (Probe.rate b c+b+1) (launch g x i p) :=
        Probe.seek_paid h law active valid
      obtain ⟨t,le,ok,hit,price⟩ := paid
      rw [tick_launch ix hi on]
      exact ⟨t,le,ok,checked_more old hit,by omega⟩
    rw [tick_done ix hi on zero]
    exact ⟨r,le_rfl,valid,retained old zero,by omega⟩
  rw [tick_paused hi on]
  exact ⟨r,le_rfl,valid,disabled old on,by omega⟩

end GMP.Near.Geo.Select

namespace GMP.Near.Geo.Select

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed

variable {E : Type} {g : Observer E} {V : Live} {b c r a d : ℕ}
    {x : Job E} {p : Sparse} {T : Test x.1.1 V x.2.2}

def charge (n a b c d : ℕ) := n*(a+Probe.rate b c+b+7)+d+2

theorem run_paid (h : Probe.Bounds E b) (law : Evaluates T g x.2.1 c)
    (base : (countFormula.run x).2 ≤ d) (cost : ∀ i, (code.run (x,i)).2 ≤ a)
    (valid : Probe.guard x.1 V p r) :
    Paid (Probe.guard x.1 V) (Found T) (Probe.rate b c) r
      (charge (count x) a b c d) (run g (x,p)) := by
  have paid := paid_loop (n := count x) (P := fun i => Answer T (Seen x.1.1 x.2.2 i))
    (f := fun i s => tick g ((x,i),s)) valid (start T)
    (fun i hi _ _ _ ok seen => tick_paid h law hi (cost i) ok seen)
  obtain ⟨t,lt,ok,z,paid⟩ := paid
  simp only [Paid,run,Cost.bind,countFormula.value]
  refine ⟨t,lt,ok,stop valid.good z,?_⟩
  rw [show a+Probe.rate b c+b+5+2 = a+Probe.rate b c+b+7 by omega] at paid
  unfold charge
  omega

def estimate (n a b d : ℕ) := charge n a b 0 d + Probe.rate b 0 + n

theorem charge_le (n a b c d : ℕ) :
    charge n a b c d ≤ estimate n a b d*(c+1) := by
  have eq : charge n a b c d = charge n a b 0 d+n*c := by
    unfold charge
    rw [show a+Probe.rate b c+b+7 = a+Probe.rate b 0+b+7+c by unfold Probe.rate; omega,
      Nat.mul_add]
    omega
  have h := Nat.mul_le_mul_right c (show n ≤ estimate n a b d by unfold estimate; omega)
  rw [eq,Nat.mul_succ]
  unfold estimate at *
  omega

theorem rate_le (n a b c d : ℕ) :
    Probe.rate b c ≤ estimate n a b d*(c+1) := by
  have h := Nat.mul_le_mul_right c (show 1 ≤ estimate n a b d by unfold estimate Probe.rate; omega)
  rw [one_mul] at h
  rw [Nat.mul_succ]
  unfold estimate Probe.rate at *
  omega

theorem estimate_small {A : Dim → ℕ} (small : Poly Dim.work A) (b d : ℕ) :
    Poly Dim.work (fun v => estimate (span v) (A v) b d) := by
  have n : Poly Dim.work span :=
    (((Poly.param _).plus 1).mul (Poly.param _)).mono count_bound
  exact ((((n.mul (((small.plus (Probe.rate b 0)).plus b).plus 7)).plus d).plus 2).plus
    (Probe.rate b 0)).add n

end GMP.Near.Geo.Select

/-!
# Query cost for arbitrary sequences of observers

The old and new unexamined counts are part of the same query
theorem. A rate fixed before executing a sequence can pay for
every expired entry at most once.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro

variable {E : Type}

theorem ask_spec (g : Observer E) : ∃ B, Poly Dim.work B ∧
    ∀ (x : Request E) (s : Shelf) V c r (T : Test (data s) V x.2),
      Valid s V r → Evaluates T g x.1 c →
      let y := ask g (x,s)
      y.1.1.1 = s.1 ∧
      Paid (fun t => Valid t V) (Found T) (B (data s).1*(c+1)) r
        (B (data s).1*(c+1)) y := by
  obtain ⟨b,h⟩ := Probe.bounded E
  obtain ⟨d,p⟩ := (Select.countFormula (E := E)).bounded
  obtain ⟨k,l,time⟩ := (Select.code (E := E)).time
  let A v := k*(Dim.work v+1)^l
  have small : Poly Dim.work A := ⟨k,l,fun _ => le_rfl⟩
  refine ⟨_,Select.estimate_small small b d,?_⟩
  rintro x ⟨z,q⟩ V c r T good law
  let u := (z,x)
  have paid := Select.run_paid (x := u) (p := q) (T := T) h law (p u)
    (a := A z.1.1) (fun i => time (u,i)) good
  obtain ⟨j,le,ok,hit,price⟩ := (paid.raise
    (Select.rate_le (Select.span z.1.1) (A z.1.1) b c d)).more (Select.charge_le _ _ _ _ _)
  exact ⟨rfl,j,le,ok,hit,price⟩

end GMP.Near.Geo
