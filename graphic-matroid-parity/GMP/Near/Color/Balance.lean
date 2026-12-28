import GMP.Near.Color.Copy

/-!
# Singleton initialization
-/

namespace GMP.Near.Color

open GMP.Cost GMP.Queries.Digit GMP.Near.Geo GMP.Near.Micro GMP.Near.Fixed GMP.Reduction.ArrayCode

namespace Initial

def write (n i : ℕ) (p : Sparse) := addEntry n (setMass n p (i+1) 1) (i+1) 0 i

structure SetUp (n j : ℕ) (p : Sparse) : Prop where
  size : p.size = slots n
  counts : ∀ c ≤ n, mass n p c = if c = 0 then 0 else if c ≤ j then 1 else 0
  first : ∀ i < j, entry n p (i+1) 0 = i

variable {n j : ℕ} {p : Sparse}

theorem SetUp.empty (n : ℕ) : SetUp n 0 (Geo.blank (slots n)) := by
  refine ⟨rfl,?_,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  intro c _
  simp only [mass,blank_read]
  split_ifs <;> omega

theorem SetUp.next (h : SetUp n j p) (lt : j < n) : SetUp n (j+1) (write n j p) := by
  have pos := Nat.zero_lt_of_lt lt
  refine ⟨sizeEntry.trans (sizeMass.trans h.size),?_,?_⟩
  · intro c _
    rw [write,entry_mass pos]
    by_cases e : j+1 = c
    · subst c
      rw [mass_hit h.size lt,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left le_rfl]
    rw [mass_keep e,h.counts c (by assumption)]
    split_ifs <;> omega
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|low
  · exact entry_hit (sizeMass.trans h.size) lt pos
  rw [write,entry_keep pos pos (Or.inl (by omega : j+1 ≠ i+1)),mass_entry pos,h.first i low]

theorem SetUp.classes (h : SetUp n n p) {s : Hue} (init : ∀ i < n, s i = i+1) :
    Classes n p s := by
  have full (c : ℕ) (hc : c ≤ n) : mass n p c = if c = 0 then 0 else 1 := by
    rw [h.counts c hc,ite_eq_left hc]
  refine ⟨h.size,?_,?_,?_,?_⟩
  · rw [Finset.sum_range_succ']
    have eq : ∀ i ∈ Finset.range n, mass n p (i+1) = 1 :=
      fun i hi => (full _ (Finset.mem_range.mp hi)).trans (ite_eq_right (Nat.succ_ne_zero _))
    rw [Finset.sum_congr rfl eq,full _ (Nat.zero_le _)]
    simp
  · intro c hc i hi
    rw [full c hc] at hi
    cases c with
    | zero => simp at hi
    | succ c =>
      simp only [ite_eq_right (Nat.succ_ne_zero _)] at hi
      rw [show i = 0 by omega,h.first c hc]
      exact hc
  · intro i hi
    rw [init i hi]
    exact hi
  intro i hi _
  rw [init i hi,full _ hi,ite_eq_right (Nat.succ_ne_zero _)]
  exact ⟨0,Nat.one_pos,h.first i hi⟩

abbrev Tick := (ℕ × ℕ) × Sparse
def sizeKey (x : Tick) := (slot x.1.1 (x.1.2+1) 0,1)
def firstKey (x : Tick) := (slot x.1.1 (x.1.2+1) 1,x.1.2)

def one : Edit (fun _ : ℕ × ℕ => 0) (fun x : Tick => write x.1.1 x.1.2 x.2) :=
  (Edit.write (Code.fixed _ (f := sizeKey) (by fixed_formula))).pipe
    (Edit.write (Code.fixed _ (f := firstKey) (by fixed_formula)))

def len : Code (fun _ : ℕ => 0) id := Code.fixed _ (by fixed_formula)
def reserve := spareCode (fun _ : ℕ => 0) (f := slots) (by fixed_formula)

def run (n : ℕ) := Cost.bind (reserve.run n) fun p => Edit.acted len one (n,p)
theorem checked : Checked Bit (fun n => keep n (run n)) :=
  .pipe reserve.checked (Edit.checkedActed len one)

theorem ready (n : ℕ) : SetUp n n (run n).1 := by
  simp only [run,Cost.bind_val,reserve.value,Edit.acted_eq,id_eq]
  exact sweep_spec (g := write n) (SetUp n) (SetUp.empty n) (fun _ hi _ h => h.next hi)

theorem price : ∃ C, ∀ n, (run n).2 ≤ C*(n+1) := by
  obtain ⟨A,d,a⟩ := reserve.time
  obtain ⟨B,⟨c,e,b⟩,cost⟩ := Edit.acted_price len one
  refine ⟨A+c+1,?_⟩
  intro n
  have pr : (reserve.run n).2 ≤ A := by simpa using a n
  have ub : B n ≤ c := by simpa using b n
  have k : (Edit.acted len one (n,(reserve.run n).1)).2 ≤ c*(n+1) :=
    (cost _).trans (Nat.mul_le_mul_right _ ub)
  rw [run,Cost.bind_cost,Nat.add_mul,Nat.add_mul,Nat.mul_succ A,one_mul]
  omega

end Initial
end GMP.Near.Color

/-!
# The single-position operation used by local unions

The list of the smaller class is scanned once. A former member
is copied into the historical list but its position is recolored
only if its color still equals the source.
-/

namespace GMP.Near.Color

open GMP.Cost GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Request (E : Type) := E × ℕ × ℕ
abbrev Conditional (E : Type) := E × ℕ × ℕ × ℕ

structure Brush (E S : Type) where
  run : (Request E) × S → Run S
  check : Checked Bit (fun v => keep v.1 (run v))
  read : S × ℕ → ℕ
  current : Formula Bit read

variable {E S : Type} {n a b i j k t : ℕ} {g : Brush E S} {e : E}

def Brush.hue (g : Brush E S) (z : S) (i : ℕ) := g.read (z,i)

def Wrote (n : ℕ) (s u : Hue) (j c : ℕ) :=
  ∀ i < n, u i = if i = j then c else s i

abbrev Reserve (S : Type) := S → ℕ → ℕ → Prop

structure Law (n : ℕ) (g : Brush E S) (e : E) (R : Reserve S) (A : ℕ) : Prop where
  trim : ∀ s t b r, R s t b → r ≤ t → R s r b
  act : ∀ s t b, R s (t+1) b → ∀ i < n, ∀ c ≤ n,
    let z := g.run ((e,i,c),s)
    ∃ b', R z.1 t b' ∧ z.2+b' ≤ b+A ∧ Wrote n (g.hue s) (g.hue z.1) i c

namespace Brush

def test (g : Brush E S) (x : Conditional E × S) :=
  decide (g.read (x.2,x.1.2.1) = x.1.2.2.1)

def testFormula (g : Brush E S) : Formula Bit (test g) := by
  unfold test
  let a : Formula Bit (fun x : Conditional E × S => g.read (x.2,x.1.2.1)) :=
    Formula.focus (h := fun x : Conditional E × S => (x.2,x.1.2.1))
      (.pair (.snd .arg) (.fst (.snd (.fst .arg)))) g.current
  exact a.eq (Formula.pure .index (.fst (.snd (.snd (.fst .arg)))))

def paint (g : Brush E S) (x : Conditional E × S) :=
  g.run ((x.1.1,x.1.2.1,x.1.2.2.2),x.2)

def whenSame (g : Brush E S) (x : Conditional E × S) :=
  branch (g.testFormula.run x) (fun _ => g.paint x) (fun _ => ret x.2)

theorem checked (g : Brush E S) : Checked Bit (fun x => keep x.1 (g.whenSame x)) := by
  have pre : Move Bit (fun x : Conditional E × S =>
      (x.1.2.2.1,(x.1.1,x.1.2.1,x.1.2.2.2),x.2)) := by certify_cost
  have post : Move Bit (fun x : ℕ × Request E × S =>
      ((x.2.1.1,x.2.1.2.1,x.1,x.2.1.2.2),x.2.2)) := by certify_cost
  exact branchKeep (e := Prod.fst) (y := g.paint) (z := fun x => ret x.2)
    g.testFormula.check (.output (.input pre (.frame g.check)) post) (.value .arg)

def Fitted (g : Brush E S) (H : ℕ) := ∀ x, (g.testFormula.run x).2+1 ≤ H

theorem fitted (g : Brush E S) : ∃ H, Fitted g H := by
  obtain ⟨c,h⟩ := g.testFormula.bounded
  exact ⟨c+1,fun _ => Nat.add_le_add_right (h _) _⟩

variable {s : S} {R : Reserve S} {A H l : ℕ}

theorem spec (ok : Law n g e R A) (fit : Fitted g H) (v : R s (t+1) l)
    (hi : i < n) (hb : b ≤ n) (a : ℕ) :
    let z := g.whenSame ((e,i,a,b),s)
    ∃ l', R z.1 t l' ∧ z.2+l' ≤ l+A+H ∧
      ∀ j < n, g.hue z.1 j = if j = i ∧ g.hue s j = a then b else g.hue s j := by
  have cost := fit ((e,i,a,b),s)
  have gate : (g.testFormula.run ((e,i,a,b),s)).1 = decide (g.hue s i = a) :=
    g.testFormula.value _
  by_cases eq : g.hue s i = a
  · obtain ⟨l',r,paid,yes⟩ := ok.act _ _ _ v i hi b hb
    simp only [whenSame,branch,gate,decide_eq_true_eq,ite_eq_left eq,paint]
    refine ⟨l',r,by omega,?_⟩
    intro j hj
    rw [yes j hj]
    by_cases same : j = i
    · subst j; simp [eq]
    simp [same]
  simp only [whenSame,branch,gate,decide_eq_true_eq,ite_eq_right eq,ret]
  refine ⟨l,ok.trim _ _ _ _ v (Nat.le_succ _),by omega,?_⟩
  intro j hj
  have ne : ¬(j = i ∧ g.hue s j = a) := fun w => eq (w.1 ▸ w.2)
  exact (ite_eq_right ne).symm

end Brush
end GMP.Near.Color

/-!
# One move and the concluding counter writes
-/

namespace GMP.Near.Color.Pass

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Plan := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Job (E : Type) := E × Plan
abbrev Data (S : Type) := Sparse × S
abbrev Iter (E S : Type) := (Job E × ℕ) × Data S
abbrev Saved := ℕ × ℕ × ℕ × ℕ
abbrev Link (E S : Type) := Saved × Conditional E × S

variable {E S : Type} (g : Brush E S)

def amount (d : Plan) := d.2.2.2.1
def site (d : Plan) := d.2.2.2.2

def address (v : Iter E S) :=
  let d := v.1.1.2
  let i := v.1.2
  let p := slot d.1 d.2.1 (i+1)
  let j := Geo.read (v.2.1,p)
  (slot d.1 d.2.2.1 (site d+i+1),j)

def formula : Formula Bit (address (E := E) (S := S)) := by fixed_formula [Geo.readFormula]

def step (g : Brush E S) (v : Iter E S) :=
  let e := v.1.1.1
  let d := v.1.1.2
  Cost.bind (formula.run v) fun t =>
  Cost.bind (Sparse.setAt (v.2.1,t)) fun p =>
    keep p (g.whenSame ((e,t.2,d.2.1,d.2.2.1),v.2.2))

theorem checkedStep : Checked Bit (fun v => keep v.1 (step g v)) := by
  have pre : Move Bit (fun v : Iter E S × ℕ × ℕ =>
      (((v.1.1.1.2.1,v.1.1.1.2.2.2.2.1,v.1.1.1.2.2.2.2.2,v.1.1.2),
        (v.1.1.1.1,v.2.2,v.1.1.1.2.2.1,v.1.1.1.2.2.2.1),v.1.2.2),v.1.2.1,v.2)) := by
    certify_cost
  have mid : Move Bit (fun v : Link E S × Sparse => ((v.1.1,v.2),v.1.2)) := by
    certify_cost
  have out : Move Bit (fun v : (Saved × Sparse) × Conditional E × S =>
      (((v.2.1.1,v.1.1.1,v.2.1.2.2.1,v.2.1.2.2.2,v.1.1.2.1,v.1.1.2.2.1),v.1.1.2.2.2),
        v.1.2,v.2.2)) := by certify_cost
  exact letKeep (e := Prod.fst) formula.check
    (.pipe (.output (.input pre (.frame Sparse.setAt_checked)) mid)
      (.output (.frame g.checked) out))

def body (g : Brush E S) (x : Job E) (i : ℕ) (s : Data S) := step g ((x,i),s)

theorem checkedLoop : Checked Bit (fun v : Job E × Data S =>
    keep v.1 (Cost.loop (amount v.1.2) (body g v.1) v.2)) := by
  have pre : Move Bit (fun v : ℕ × Job E × Data S => ((v.2.1,v.1),v.2.2)) := by
    certify_cost
  exact GMP.Reduction.ArrayCode.checkedLoop (n := fun z : Job E => amount z.2)
    (body := fun i z => body g z i) (by unfold amount; certify_cost)
    (.output (.input pre (checkedStep g)) (.split .fst .arg))

def first (z : Job E × Sparse) := (slot z.1.2.1 z.1.2.2.1 0,0)
def last (z : Job E × Sparse) := (slot z.1.2.1 z.1.2.2.2.1 0,amount z.1.2+site z.1.2)

def close (z : Job E × Sparse) :=
  let d := z.1.2
  finish d.1 d.2.1 d.2.2.1 (amount d) (site d) z.2

def closeEdit : Geo.Edit (fun _ : Job E => 0) close :=
  (Geo.Edit.write (Code.fixed _ (f := first) (by fixed_formula))).pipe
    (Geo.Edit.write (Code.fixed _ (f := last) (by fixed_formula)))

def finalize (v : Job E × Data S) :=
  let r := closeEdit.run (v.1,v.2.1)
  ((r.1,v.2.2),r.2)

theorem checkedFinalize :
    Checked Bit (fun v : Job E × Data S => keep v.1 (finalize v)) := by
  have pre : Move Bit (fun v : Job E × Data S => (v.2.2,v.1,v.2.1)) := by certify_cost
  have post : Move Bit (fun v : S × Job E × Sparse => (v.2.1,v.2.2,v.1)) := by certify_cost
  exact .output (.input pre (.frame closeEdit.checked)) post

def run (g : Brush E S) (v : Job E × Data S) :=
  Cost.bind (Cost.loop (amount v.1.2) (body g v.1) v.2) fun y => finalize (v.1,y)

theorem checked : Checked Bit (fun v => keep v.1 (run g v)) :=
  .pipe (checkedLoop g) checkedFinalize

end GMP.Near.Color.Pass

namespace GMP.Near.Color.Pass

open GMP.Cost

variable {n a b i j l : ℕ} {p : Sparse} {s u v : Hue}

def Moved (n : ℕ) (p : Sparse) (s : Hue) (a i j : ℕ) :=
  s j = a ∧ ∃ t < i, entry n p a t = j

def Shaded (n : ℕ) (p : Sparse) (s u : Hue) (a b i : ℕ) :=
  ∀ j < n, (Moved n p s a i j → u j = b) ∧ (¬Moved n p s a i j → u j = s j)

theorem Shaded.start (n : ℕ) (p : Sparse) (s : Hue) (a b : ℕ) :
    Shaded n p s s a b 0 := by
  intro j _
  exact ⟨fun m => (Nat.not_lt_zero _ m.2.choose_spec.1).elim,fun _ => rfl⟩

theorem Shaded.next (old : Shaded n p s u a b i) (ne : a ≠ b)
    (update : ∀ j < n, v j = if j = entry n p a i ∧ u j = a then b else u j) :
    Shaded n p s v a b (i+1) := by
  intro j hj
  rw [update _ hj]
  by_cases hit : Moved n p s a i j
  · have yes : Moved n p s a (i+1) j := by
      obtain ⟨s,t,lt,eq⟩ := hit
      exact ⟨s,t,Nat.lt_succ_of_lt lt,eq⟩
    rw [(old _ hj).1 hit,ite_eq_right (fun h => ne h.2.symm)]
    exact ⟨fun _ => rfl,fun m => (m yes).elim⟩
  rw [(old _ hj).2 hit]
  have iff : Moved n p s a (i+1) j ↔ j = entry n p a i ∧ s j = a := by
    constructor
    · rintro ⟨h,t,lt,e⟩
      rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|lt
      · exact ⟨e.symm,h⟩
      exact (hit ⟨h,t,lt,e⟩).elim
    exact fun h => ⟨h.2,i,Nat.lt_succ_self i,h.1.symm⟩
  rw [iff]
  exact ⟨fun h => ite_eq_left h,fun h => ite_eq_right h⟩

theorem Shaded.changed (old : Shaded n p s u a b (mass n p a))
    (g : Classes n p s) (pos : 0 < a) : Changed n s u a b := by
  intro j hj
  by_cases eq : s j = a
  · rw [ite_eq_left eq]
    have m := g.present j hj (eq.symm ▸ pos)
    rw [eq] at m
    exact (old j hj).1 ⟨eq,m⟩
  rw [ite_eq_right eq]
  exact (old j hj).2 (fun v => eq v.1)

variable {E S : Type}

structure Bounds (g : Brush E S) (C : ℕ) : Prop where
  read : ∀ z : Iter E S, (formula.run z).2 ≤ C
  check : g.Fitted C
  close : ∀ z : Job E × Sparse, (closeEdit.run z).2 ≤ C

theorem bounded (g : Brush E S) : ∃ C, Bounds g C := by
  obtain ⟨A,ta⟩ := (formula (E := E) (S := S)).bounded
  obtain ⟨B,tb⟩ := g.fitted
  obtain ⟨K,w,h⟩ := (closeEdit (E := E)).time
  refine ⟨A+B+K,fun _ => (ta _).trans (by omega),fun _ => (tb _).trans (by omega),?_⟩
  intro z
  have low : (closeEdit.run z).2 ≤ K := by simpa using h z
  omega

end GMP.Near.Color.Pass

/-!
# Summing a loop with state-dependent credit
-/

namespace GMP.Near.Color

open GMP.Cost

theorem paid_loop {S : Type} {n c : ℕ} {f : ℕ → S → Run S}
    (I : ℕ → S → ℕ → Prop) {s : S} {b : ℕ}
    (initial : I 0 s b)
    (next : ∀ i < n, ∀ x a, I i x a →
      let z := f i x
      ∃ a', I (i+1) z.1 a' ∧ z.2+a' ≤ a+c) :
    let z := loop n f s
    ∃ b', I n z.1 b' ∧ z.2+b' ≤ b+(n*(c+2)+1) := by
  induction n with
  | zero => exact ⟨b,initial,by simp [Nat.add_comm]⟩
  | succ n ih =>
    obtain ⟨u,ok,paid⟩ := ih (fun i hi => next i (Nat.lt_succ_of_lt hi))
    obtain ⟨v,g,cost⟩ := next n (Nat.lt_succ_self n) _ _ ok
    simp only [loop_succ,Nat.succ_mul]
    exact ⟨v,g,by omega⟩

namespace Pass

variable {E S : Type} {g : Brush E S} {e : E} {R : Reserve S} {A C v r i n a b : ℕ}
    {p q : Sparse} {s y : S}

def plan (n : ℕ) (p : Sparse) (a b : ℕ) : Plan := (n,a,b,mass n p a,mass n p b)

structure Allowed (n : ℕ) (p : Sparse) (s : Hue) (a b : ℕ) : Prop extends Classes n p s where
  first : a ≤ n
  last : b ≤ n
  ne : a ≠ b
  pos : 0 < a

structure Working (g : Brush E S) (R : Reserve S) (n a b : ℕ) (p : Sparse)
    (s : S) (r i : ℕ) (z : Data S) (v : ℕ) : Prop where
  copied : Copied n p z.1 a b i
  shaded : Shaded n p (g.hue s) (g.hue z.2) a b i
  keys : R z.2 (r+(mass n p a-i)) v

theorem Working.start (ok : Classes n p (g.hue s)) (h : R s (r+mass n p a) v) :
    Working g R n a b p s r 0 (p,s) v :=
  ⟨Copied.start ok a b,Shaded.start _ _ _ _ _,h⟩

theorem one (price : Bounds g C) (law : Law n g e R A) (valid : Allowed n p (g.hue s) a b)
    (hi : i < mass n p a) (prior : Working g R n a b p s r i (q,y) v) :
    let z := body g (e,plan n p a b) i (q,y)
    ∃ v', Working g R n a b p s r (i+1) z.1 v' ∧ z.2+v' ≤ v+(A+2*C+38) := by
  let j := entry n p a i
  have hj : j < n := valid.members _ valid.first i hi
  have enough := prior.keys
  change R y (r+(mass n p a-i)) v at enough
  rw [show r+(mass n p a-i) = r+(mass n p a-(i+1))+1 by omega] at enough
  obtain ⟨v',used,cost,change⟩ := Brush.spec law price.check enough hj valid.last a
  let x := (((e,plan n p a b),i),(q,y))
  have read := price.read x
  have hk : (formula.run x).1 = (slot n b (mass n p b+i+1),j) :=
    (formula.value x).trans (Prod.ext rfl (prior.copied.keep _ valid.first i hi))
  let w := slot n b (mass n p b+i+1)
  have paid := Sparse.bound_setAt q w j
  have copy := prior.copied.next valid.toClasses valid.first valid.last valid.ne hi
  have color := prior.shaded.next valid.ne change
  change ∃ v', Working g R n a b p s r (i+1) (step g x).1 v' ∧
    (step g x).2+v' ≤ v+(A+2*C+38)
  simp only [step,Cost.bind,hk,GMP.Reduction.ArrayCode.keep]
  refine ⟨v',⟨copy,color,used⟩,?_⟩
  change (formula.run x).2 + ((Sparse.setAt (q,w,j)).2+
    (g.whenSame ((e,j,a,b),y)).2+1)+1+v' ≤ _
  omega

end Pass
end GMP.Near.Color

namespace GMP.Near.Color.Pass

open GMP.Cost

variable {E S : Type} {g : Brush E S} {e : E} {R : Reserve S} {A C v r n a b : ℕ}
    {p : Sparse} {s : S}

theorem run_paid (price : Bounds g C) (law : Law n g e R A) (valid : Allowed n p (g.hue s) a b)
    (h : R s (r+mass n p a) v) :
    let z := run g ((e,plan n p a b),p,s)
    ∃ w, R z.1.2 r w ∧ z.2+w ≤ v+(mass n p a*(A+2*C+40)+C+2) ∧
      Joined n p z.1.1 a b ∧ Changed n (g.hue s) (g.hue z.1.2) a b := by
  have whole := paid_loop (n := mass n p a) (f := body g (e,plan n p a b))
    (Working g R n a b p s r) (Working.start valid.toClasses h)
    (fun _ lt _ _ prior => one price law valid lt prior)
  obtain ⟨w,final,bound⟩ := whole
  have keys := final.keys
  rw [Nat.sub_self,Nat.add_zero] at keys
  have moved := final.copied.done valid.toClasses valid.first valid.last valid.ne
  have changed := final.shaded.changed valid.toClasses valid.pos
  let y := loop (mass n p a) (body g (e,plan n p a b)) (p,s)
  let j := ((e,plan n p a b),y.1.1)
  have size := price.close j
  simp only [run,Cost.bind,finalize,closeEdit.value]
  refine ⟨w,keys,?_,moved,changed⟩
  change y.2+(closeEdit.run j).2+1+w ≤ _
  change y.2+w ≤ v+(mass n p a*(A+2*C+38+2)+1) at bound
  rw [show A+2*C+38+2=A+2*C+40 by omega] at bound
  omega

theorem paid (price : Bounds g C) (law : Law n g e R A) (valid : Allowed n p (g.hue s) a b)
    (smaller : mass n p a ≤ mass n p b) (pos : 0 < mass n p a)
    {h : ℕ} (limit : n ≤ 2^h) (credit : R s (debt n h p (g.hue s)) v) :
    let z := run g ((e,plan n p a b),p,s)
    let k := A+3*C+43
    ∃ w, R z.1.2 (debt n h z.1.1 (g.hue z.1.2)) w ∧
      z.2+w+k*debt n h z.1.1 (g.hue z.1.2)+1 ≤ v+k*debt n h p (g.hue s) ∧
      Classes n z.1.1 (g.hue z.1.2) ∧ Changed n (g.hue s) (g.hue z.1.2) a b ∧
      debt n h z.1.1 (g.hue z.1.2) < debt n h p (g.hue s) := by
  have low : mass n p a ≤ debt n h p (g.hue s) := by
    have pair := valid.toClasses.pair valid.first valid.last valid.ne
    have dec := weight_decrease (pair.trans limit) smaller pos
    rw [debt,budget,pair_sum _ valid.first valid.last valid.ne]
    omega
  let r := debt n h p (g.hue s) - mass n p a
  have eq : r+mass n p a = debt n h p (g.hue s) := Nat.sub_add_cancel low
  obtain ⟨w,ready,pay,m,c⟩ := run_paid price law valid (r := r) (eq.symm ▸ credit)
  have d := m.toShift.less valid.toClasses limit smaller pos c valid.pos
  have cut := Nat.mul_le_mul_left (A+3*C+43) d
  have saved := Nat.mul_le_mul_right (mass n p a) (show A+2*C+40+(C+3) ≤ A+3*C+43 by omega)
  have once := Nat.mul_le_mul_left (C+3) (Nat.succ_le_of_lt pos)
  rw [Nat.mul_add] at cut
  rw [Nat.add_mul,Nat.mul_comm (A+2*C+40)] at saved
  rw [Nat.mul_one] at once
  exact ⟨w,law.trim _ _ _ _ ready (by unfold r; omega),by omega,
    m.correct valid.toClasses c valid.pos,c,by omega⟩

end GMP.Near.Color.Pass
