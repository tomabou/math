import NR53.UnionCost
import NR53.EchoFixed
import NR53.Magnitude

/-! Affine relations on the links of a disjoint set forest. The path length used by the program is an explicit input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Wires
open NR53.Union

section

abbrev Aff (F : Type) := ℕ × F × F
abbrev Net (F : Type) := Links × Mem (F × F)
abbrev Eqn (F : Type) := (ℕ × F) × (ℕ × F) × F

variable {F : Type} [Field F] [DecidableEq F] {h : Net F} {f : Mem F}
  {u v : Aff F} {e : Eqn F} {l i j n : ℕ}

def initial (F : Type) [Field F] : Net F := (Union.empty,fun _ => (1,0))

def Holds (f : Mem F) (e : Eqn F) :=
  e.1.2 * f e.1.1 + e.2.1.2 * f e.2.1.1 = e.2.2

def Sound (f : Mem F) (h : Net F) :=
  ∀ i, (h.2 i).1 ≠ 0 ∧ f i = (h.2 i).1 * f (up h.1 i) + (h.2 i).2

def eval (u : Aff F) (f : Mem F) := u.2.1 * f u.1 + u.2.2

def next (h : Net F) (u : Aff F) : Aff F :=
  let p := h.2 u.1
  (up h.1 u.1,u.2.1*p.1,u.2.1*p.2+u.2.2)

def path (h : Net F) (i : ℕ) := scan (i,(1:F),(0:F)) (fun _ => next h)

theorem index (h : Net F) (i l : ℕ) : (path h i l).1 = root h.1 l i := by
  induction l with
  | zero => rfl
  | succ l ih => exact congrArg (up h.1) ih

theorem valid (a : Sound f h) (i l : ℕ) :
    (path h i l).2.1 ≠ 0 ∧ f i = eval (path h i l) f := by
  induction l with
  | zero => simp [path,scan,eval]
  | succ l ih =>
    let u := path h i l
    obtain ⟨x,y⟩ := a u.1
    refine ⟨mul_ne_zero ih.1 x,ih.2.trans ?_⟩
    change u.2.1 * f u.1 + u.2.2 =
      u.2.1 * (h.2 u.1).1 * f (up h.1 u.1) + (u.2.1 * (h.2 u.1).2 + u.2.2)
    rw [y];ring

theorem first (f : Mem F) : Sound f (initial F) := by
  intro i
  simp [initial,up,Union.read,Union.empty]

end

/-! A constraint on the original variables becomes a single two-variable equation on their current roots. -/
section
variable {F : Type} [Field F] [DecidableEq F] {h : Net F} {f : Mem F}
  {u v : Aff F} {e : Eqn F} {l i j n : ℕ}

def rewriteAt (e : Eqn F) (u v : Aff F) : Eqn F :=
  ((u.1,e.1.2*u.2.1),(v.1,e.2.1.2*v.2.1),e.2.2-e.1.2*u.2.2-e.2.1.2*v.2.2)

def reduce (h : Net F) (l : ℕ) (e : Eqn F) :=
  rewriteAt e (path h e.1.1 l) (path h e.2.1.1 l)

def expand (h : Net F) (l : ℕ) (f : Mem F) : Mem F := fun i => eval (path h i l) f

def Dual (e : Eqn F) := e.1.2 ≠ 0 ∧ e.2.1.2 ≠ 0
instance (e : Eqn F) : Decidable (Dual e) := inferInstanceAs (Decidable (e.1.2 ≠ 0 ∧ e.2.1.2 ≠ 0))

theorem reduced (h : Net F) (l : ℕ) (e : Eqn F) (f : Mem F) :
    Holds f (reduce h l e) ↔ Holds (expand h l f) e := by
  simp only [Holds,reduce,rewriteAt,expand,eval]
  constructor <;> intro w <;> linear_combination w

theorem Holds.reduceAt (a : Holds f e) (b : Sound f h) (l : ℕ) :
    Holds f (reduce h l e) := by
  rw [reduced,show expand h l f = f from funext fun i => (valid b i l).2.symm]
  exact a

theorem active (b : Sound f h) (l : ℕ) (e : Eqn F) :
    Dual (reduce h l e) ↔ Dual e := by
  have a := (valid b e.1.1 l).1
  have c := (valid b e.2.1.1 l).1
  simp only [Dual,reduce,rewriteAt,mul_ne_zero_iff]
  tauto

/-! When both coefficients are nonzero, store on the smaller root a formula expressing its value as an affine function of the larger root. -/
def shift (a b : ℕ × F) (c : F) := (-a.2 / b.2,c/b.2)

def arc (h : Net F) (a b : ℕ × F) (c : F) := store h.2 b.1 (shift a b c)

theorem attach {a b : ℕ × F} {c : F} (z : Sound f h)
    (x : a.2 ≠ 0) (y : b.2 ≠ 0) (p : a.2 * f a.1 + b.2 * f b.1 = c) (k : ℕ) :
    Sound f (link h.1 a.1 b.1 k,arc h a b c) := by
  intro i
  by_cases d : i = b.1
  · subst i
    simp only [arc,store_same,shift,div_ne_zero_iff,neg_ne_zero]
    refine ⟨⟨x,y⟩,?_⟩
    rw [show up (link h.1 a.1 b.1 k) b.1 = a.1 by simp [up,Union.read,link]]
    field_simp
    linear_combination p
  simp only [arc,store_other _ _ d,up_other _ _ _ _ d]
  exact z i

def graft (h : Net F) (e : Eqn F) : Net F :=
  let i := e.1.1
  let j := e.2.1.1
  (combine h.1 i j,if i = j then h.2 else if mass h.1 i < mass h.1 j then
    arc h e.2.1 e.1 e.2.2 else arc h e.1 e.2.1 e.2.2)

theorem grafted (z : Sound f h) (v : Dual e) (p : Holds f e) : Sound f (graft h e) := by
  unfold graft combine
  dsimp only
  split
  · exact z
  split
  · exact attach z v.2 v.1 ((add_comm ..).trans p) _
  · exact attach z v.1 v.2 p _

def add (h : Net F) (l : ℕ) (e : Eqn F) :=
  if Dual e then graft h (reduce h l e) else h

theorem Sound.added (z : Sound f h) (p : Holds f e) (l : ℕ) :
    Sound f (add h l e) := by
  unfold add
  split
  next v => exact grafted z ((active z ..).mpr v) (p.reduceAt z l)
  exact z

/-! After compression each equation depends on at most one root. Write its forced value or leave that root free. -/
def unary (e : Eqn F) : ℕ × F :=
  (if e.1.2 = 0 then e.2.1.1 else e.1.1,e.1.2 + e.2.1.2)

def Solo (e : Eqn F) := Dual e → e.1.1 = e.2.1.1

theorem solo (h : Solo e) (f : Mem F) :
    Holds f e ↔ (unary e).2 * f (unary e).1 = e.2.2 := by
  simp only [unary,Holds,add_mul]
  by_cases p : e.1.2 = 0
  · simp [p]
  rw [ite_eq_right p]
  by_cases q : e.2.1.2 = 0
  · simp [q]
  rw [h ⟨p,q⟩]

def setRoot (a : Mem F) (e : Eqn F) :=
  if (unary e).2 = 0 then a else store a (unary e).1 (e.2.2 / (unary e).2)

theorem sets (g : Solo e) (p : Holds f e) (a : Mem F) :
    Holds (setRoot a e) e := by
  rw [solo g] at p ⊢
  unfold setRoot
  split
  next h => rwa [h,zero_mul] at p ⊢
  next h => rw [store_same,mul_div_cancel₀ _ h]

theorem preserve {b : Eqn F} (g : Solo e) (p : Holds f e) (r : Solo b)
    (s : Holds f b) {a : Mem F} (q : Holds a b) :
    Holds (setRoot a e) b := by
  rw [solo g] at p
  rw [solo r] at q s ⊢
  unfold setRoot
  split
  · exact q
  next h =>
    by_cases y : (unary b).1 = (unary e).1
    · rw [y,store_same,← p,mul_div_cancel_left₀ _ h,← y]; exact s
    rw [store_other _ _ y]
    exact q

end

/-! Scalar code for the affine forest. Attaching a root uses a constant number of accesses and field operations. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {s : X → Net F} {c : X → Eqn F} {u v : X → Aff F}

theorem fixed_initial : Fixed F (fun _ : X => initial F) := by
  have z := (Fixed.num (X:=X) (F:=F) 0).empty
  exact (z.pair (z.pair z)).pair ((Fixed.lit 1).pair (.lit 0)).empty

theorem fixed_next (z : Fixed F s) (x : Fixed F u) :
    Fixed F (fun i => next (s i) (u i)) := by
  have p := z.snd.get x.fst
  exact (fixed_up z.fst x.fst).pair ((x.snd.fst.mul p.fst).pair
    ((x.snd.fst.mul p.snd).add x.snd.snd))

theorem fixed_reduce (z : Fixed F c) (x : Fixed F u) (y : Fixed F v) :
    Fixed F (fun i => rewriteAt (c i) (u i) (v i)) :=
  (x.fst.pair (z.fst.snd.mul x.snd.fst)).pair ((y.fst.pair
    (z.snd.fst.snd.mul y.snd.fst)).pair ((z.snd.snd.sub
    (z.fst.snd.mul x.snd.snd)).sub (z.snd.fst.snd.mul y.snd.snd)))

theorem fixed_arc {a b : X → ℕ × F} {k : X → F} (z : Fixed F s)
    (x : Fixed F a) (y : Fixed F b) (r : Fixed F k) :
    Fixed F (fun i => arc (s i) (a i) (b i) (k i)) := by
  have n := ((Fixed.lit 0).sub x.snd).congr (g:=fun i => -(a i).2) (fun i => zero_sub _)
  exact z.snd.put y.fst ((n.div y.snd).pair (r.div y.snd))

theorem fixed_graft (z : Fixed F s) (r : Fixed F c) :
    Fixed F (fun i => graft (s i) (c i)) := by
  have x := r.fst
  have y := r.snd.fst
  exact ((z.fst.pair (x.fst.pair y.fst)).seq fixed_combine).pair
    (Fixed.by_test (x.fst.eq y.fst) z.snd
      (Fixed.by_test ((fixed_mass z.fst x.fst).lt (fixed_mass z.fst y.fst))
        (fixed_arc z y x r.snd.snd) (fixed_arc z x y r.snd.snd)))

theorem fixed_set {a : X → Mem F} (z : Fixed F a) (r : Fixed F c) :
    Fixed F (fun i => setRoot (a i) (c i)) := by
  have b := r.fst.snd.add r.snd.fst.snd
  have j := Fixed.by_test r.fst.snd.isZero r.snd.fst.fst r.fst.fst
  exact Fixed.by_test b.isZero z (z.put j (r.snd.snd.div b))

/-! Two bounded path traversals suffice for each input equation. Both the solution test and the union step are executable scalar operations. -/
section
variable {a : I → X} {h : I → Net F} {r : I → Eqn F} {l j : I → ℕ}

theorem paid_path (p : Paid F a h T) (m : Paid F a j T) (q : Paid F a l T)
    (b : Budget T) (e : ∀ i, (l i:ℝ) ≤ T i) :
    Paid F a (fun i => path (h i) (j i) (l i)) T := by
  have z := Fixed.var (F:=F) (X:=((Net F × ℕ × ℕ) × ℕ) × Aff F)
  exact (p.pair (m.pair q)).seq (Fixed.right.snd.payScan
    (Fixed.right.fst.pair ((Fixed.lit 1).pair (.lit 0))) (fixed_next z.fst.fst.fst z.snd) _ b e)

theorem paid_reduce (p : Paid F a h T) (q : Paid F a l T) (u : Paid F a r T)
    (b : Budget T) (e : ∀ i, (l i:ℝ) ≤ T i) :
    Paid F a (fun i => reduce (h i) (l i) (r i)) T :=
  (u.pair ((paid_path p u.fst.fst q b e).pair (paid_path p u.snd.fst.fst q b e))).thenFixed
    (fixed_reduce Fixed.left Fixed.right.fst Fixed.right.snd) b

theorem fixed_dual (u : Fixed F c) : Fixed F (fun i => decide (Dual (c i))) :=
  (u.fst.snd.isZero.neg.both u.snd.fst.snd.isZero.neg).congr (by intro i; apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq]; simp [Dual])

theorem paid_add (p : Paid F a h T) (q : Paid F a l T) (u : Paid F a r T)
    (b : Budget T) (e : ∀ i, (l i:ℝ) ≤ T i) :
    Paid F a (fun i => add (h i) (l i) (r i)) T := by
  have z := Fixed.var (F:=F) (X:=Eqn F × Net F × Eqn F)
  exact (u.pair (p.pair (paid_reduce p q u b e))).thenFixed
    (Fixed.by_test (fixed_dual z.fst) (fixed_graft z.snd.fst z.snd.snd) z.snd.fst) b

end

end

/-! The ordinary union forest with sizes gives a uniform logarithmic depth guarantee for every endpoint. The auxiliary affine data do not enter the size accounting. -/
section
variable {F : Type} [Field F] [DecidableEq F] {h : Net F} {f : Mem F}
  {u v : Aff F} {e : Eqn F} {l i j n : ℕ}

def Legal (n : ℕ) (e : Eqn F) := e.1.1 < n ∧ e.2.1.1 < n

def paired (h : Net F) (l : ℕ) (e : Eqn F) :=
  root h.1 l e.1.1 = root h.1 l e.2.1.1

def Good (h : Net F) (n : ℕ) :=
  ∃ b : Fin n → Fin n, Union.Represents Fin.val b h.1

theorem paired_iff {b : Fin n → Fin n} (g : Represents Fin.val b h.1) (k : Legal n e) :
    paired h (logFactor n) e ↔ b ⟨e.1.1,k.1⟩ = b ⟨e.2.1.1,k.2⟩ := by
  obtain ⟨t⟩ := g
  have w : logFactor (Fintype.card (Fin n)) ≤ logFactor n := by simp
  unfold paired
  exact (iff_of_eq (congrArg₂ Eq (t.head_eq ⟨_,k.1⟩ w) (t.head_eq ⟨_,k.2⟩ w))).trans
    (t.equiv ..)

theorem linked (p : Dual e) :
    (add h l e).1 = Union.merge h.1 l e.1.1 e.2.1.1 := by
  simp only [add,ite_eq_left p,graft,reduce,rewriteAt,index,Union.merge]

theorem more (z : Good h n) (g : Legal n e) :
    let h' := add h (logFactor n) e
    Good h' n ∧ (Dual e → paired h' (logFactor n) e) ∧
      ∀ t : Eqn F, Legal n t → paired h (logFactor n) t → paired h' (logFactor n) t := by
  intro h'
  by_cases p : Dual e
  · obtain ⟨b,q⟩ := z
    let x : Fin n := ⟨e.1.1,g.1⟩
    let y : Fin n := ⟨e.2.1.1,g.2⟩
    have a : Represents Fin.val (Union.join b x y) h'.1 := by
      unfold h'
      rw [linked p]
      exact q.merge (by simp) x y
    refine ⟨⟨_,a⟩,fun _ => (paired_iff a g).mpr ?_,fun t r d => (paired_iff a r).mpr ?_⟩
    · change Union.join b x y x = Union.join b x y y
      simp [Union.join]
    simp only [Union.join,(paired_iff q r).mp d]
  simp only [h',add,ite_eq_right p]
  exact ⟨z,fun c => (p c).elim,fun _ _ d => d⟩

/-! The first pass merges endpoints, preserving every possible solution. The second pass assigns the remaining scalar values. -/
section
variable {b : Mem (Eqn F)} {k : ℕ}

def network (b : Mem (Eqn F)) (l : ℕ) := scan (initial F) (fun i h => add h l (b i))

def assigned (b : Mem (Eqn F)) (l : ℕ) (h : Net F) :=
  scan (fun _ => (0:F)) (fun i a => setRoot a (reduce h l (b i)))

theorem joined (q : ∀ i < k, Legal n (b i)) :
    Good (network b (logFactor n) k) n ∧
    ∀ i < k, Dual (b i) → paired (network b (logFactor n) k) (logFactor n) (b i) := by
  induction k with
  | zero => exact ⟨⟨id,singletons (fun _ _ e => Fin.ext e)⟩,by simp⟩
  | succ k ih =>
    obtain ⟨w,r⟩ := ih (fun i a => q i (by omega))
    obtain ⟨g,u,v⟩ := more w (q _ (Nat.lt_succ_self _))
    refine ⟨g,fun i a t => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|a
    · exact u t
    exact v _ (q _ (by omega)) (r i a t)

theorem faithful (p : ∀ i < k, Holds f (b i)) (l : ℕ) : Sound f (network b l k) := by
  induction k with
  | zero => exact first f
  | succ k ih => exact (ih (fun i a => p _ (by omega))).added (p _ (by omega)) l

theorem direct (q : ∀ i < k, Legal n (b i)) (p : ∀ i < k, Holds f (b i)) :
    ∀ i < k, Solo (reduce (network b (logFactor n) k) (logFactor n) (b i)) := by
  intro i a d
  have m := (joined q).2 i a ((active (faithful p _) ..).mp d)
  simp only [reduce,rewriteAt,index]
  exact m

theorem apply_all (p : ∀ i < k, Holds f (reduce h l (b i)))
    (d : ∀ i < k, Solo (reduce h l (b i))) :
    ∀ i < k, Holds (assigned b l h k) (reduce h l (b i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have w := ih (fun i a => p i (by omega)) (fun i a => d i (by omega))
    intro i a
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ a) with rfl|a'
    · exact sets (d _ a) (p _ a) _
    exact preserve (d k (by omega)) (p k (by omega)) (d i a) (p i a) (w i a')

end

/-! Recover a concrete vector for any consistent input. No hypothesis is needed on the order of the equations or on the characteristic of the field. -/
abbrev SetUp (F : Type) := ℕ × Mem (Eqn F)

def readout (n : ℕ) (h : Net F) (l : ℕ) (a : Mem F) :=
  tab 0 n (expand h l a)

def solve (n : ℕ) (b : SetUp F) :=
  let l := logFactor n
  let h := network b.2 l b.1
  readout n h l (assigned b.2 l h b.1)

def Bounded (n : ℕ) (b : SetUp F) := ∀ i < b.1, Legal n (b.2 i)
def Fits (b : SetUp F) (a : Mem F) := ∀ i < b.1, Holds a (b.2 i)

theorem solves {b : SetUp F} (q : Bounded n b) (p : Fits b f) :
    Fits b (solve n b) := by
  intro i a
  let l := logFactor n
  let h := network b.2 l b.1
  have y := faithful p l
  have r := apply_all (h:=h) (l:=l) (k:=b.1) (b:=b.2)
    (fun j u => (p j u).reduceAt y l) (direct q p) i a
  change Holds (tab 0 n (expand h l (assigned b.2 l h b.1))) _
  rw [Holds,tab_in _ _ (q _ a).1,tab_in _ _ (q _ a).2]
  exact (reduced ..).mp r

def met (b : SetUp F) (a : Mem F) :=
  decide (bucket (fun _ => 0) (fun i =>
    let e := b.2 i
    !(decide (e.1.2*a e.1.1+e.2.1.2*a e.2.1.1-e.2.2=0))) b.1 0 = 0)

theorem met_iff (b : SetUp F) (a : Mem F) : met b a = true ↔ Fits b a := by
  rw [met,decide_eq_true_eq,← not_ne_iff,bucket_iff]
  simp [Fits,Holds,sub_eq_zero]

end

/-! A tabulated vector from the forest and a separate validation pass over every original equation. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {s : X → Net F} {c : X → Eqn F}
variable {a : I → X} {h : I → Net F} {r : I → Eqn F} {l j : I → ℕ}
variable {b : I → SetUp F} {n : I → ℕ}
variable (u : Budget T) (g : Budget (fun i => (l i:ℝ)))

section

include u in
theorem paid_met (y : I → SetUp F × Mem F) (p : ∀ i, ((y i).1.1:ℝ) ≤ T i) :
    Paid F y (fun i => met (y i).1 (y i).2) T := by
  have z := Fixed.var (F:=F) (X:=(SetUp F × Mem F) × ℕ)
  have e := z.fst.fst.snd.get z.snd
  have f := z.fst.snd
  have t := (((e.fst.snd.mul (f.get e.fst.fst)).add
    (e.snd.fst.snd.mul (f.get e.snd.fst.fst))).sub e.snd.snd).isZero.neg
  have m := Fixed.left.fst.bucket (.num 0) t y u p
  exact m.thenFixed ((Fixed.var.get (.num 0)).eq (.num 0)) u

end

/-! Pay for both scans at the computed path length. Free variables use the zero default in the scalar array. -/
section

include u g
theorem paid_network (v : Paid F a b T) (w : Paid F a l T)
    (p : ∀ i, ((b i).1:ℝ)*l i ≤ T i) :
    Paid F a (fun i => network (b i).2 (l i) (b i).1) T := by
  apply (v.pair w).seq
  apply Paid.loop (s:=fun i => network (b i).2 (l i)) u g 1
    (by simpa using p) Paid.input.fst.fst (fixed_initial.paid _ u)
  let z := Fixed.var (F:=F) (X:=((SetUp F × ℕ) × ℕ) × Net F)
  let y := fun j : Tick (fun i => (b i).1) =>
    (((b j.1,l j.1),j.2.val),network (b j.1).2 (l j.1) j.2.val)
  have d : Budget (fun j : Tick (fun i => (b i).1) => (l j.1:ℝ)) := fun j => g _
  exact paid_add Paid.input.snd Paid.input.fst.fst.snd
    ((z.fst.fst.fst.snd.get z.fst.snd).paid y d) d (fun _ => le_rfl)

theorem paid_assign (v : Paid F a b T) (w : Paid F a l T) (c : Paid F a h T)
    (p : ∀ i, ((b i).1:ℝ)*l i ≤ T i) :
    Paid F a (fun i => assigned (b i).2 (l i) (h i) (b i).1) T := by
  apply (v.pair (w.pair c)).seq
  apply Paid.loop (s:=fun i => assigned (b i).2 (l i) (h i)) u g 1
    (by simpa using p) Paid.input.fst.fst ((Fixed.lit 0).empty.paid _ u)
  let z := Fixed.var (F:=F) (X:=((SetUp F × ℕ × Net F) × ℕ) × Mem F)
  let y := fun j : Tick (fun i => (b i).1) =>
    (((b j.1,l j.1,h j.1),j.2.val),assigned (b j.1).2 (l j.1) (h j.1) j.2.val)
  have d : Budget (fun j : Tick (fun i => (b i).1) => (l j.1:ℝ)) := fun j => g _
  have s := (z.fst.fst.fst.snd.get z.fst.snd).paid y d
  have r := Paid.input (F:=F) (a:=y) (T:=fun j => (l j.1:ℝ))
  have k := paid_reduce r.fst.fst.snd.snd r.fst.fst.snd.fst s d (fun _ => le_rfl)
  exact (r.snd.pair k).thenFixed (fixed_set Fixed.left Fixed.right) d

end

end

end NR53.Wires
