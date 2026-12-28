import GMP.Execution.Erase
import Mathlib.Data.Finset.Card

/-!
# What a checked procedure can do for free

If an execution has zero cost, the procedure at every input consists
of a single structural move. This law is uniform in the field.
-/

namespace GMP.Cost

variable {F X Y : Type} [Field F] [DecidableEq F]

theorem Expr.zero_cost {p : X → Run Y} (h : Expr F p) (x : X) (z : (p x).2 = 0) :
    ∃ f : X → Y, View F f ∧ p = fun y => ret (f y) := by
  induction h with
  | value _ v => exact ⟨_,v,rfl⟩
  | idx o _ _ => cases o <;> cases z
  | field o _ _ => cases o <;> cases z
  | input v _ ih =>
    obtain ⟨_,q,rfl⟩ := ih _ z
    exact ⟨_,.comp v q,rfl⟩
  | isZero | neg | conj | disj | read | sparseRead | size | branch | bind => cases z

private theorem loop_pos {X : Type} {b : ℕ → X → Run X} {n : ℕ} {x : X} :
    0 < (Cost.loop n b x).2 := by
  unfold Cost.loop
  cases n <;> simp only [loopFrom] <;> omega

private theorem until_pos {X : Type} {b : ℕ → X → Run (X × Bool)} {n : ℕ} {x : X} :
    0 < (Cost.repeatUntil n b x).2 := by
  unfold Cost.repeatUntil
  cases n with
  | zero => exact Nat.one_pos
  | succ n =>
    simp only [untilFrom]
    split <;> omega

theorem Checked.zero_cost {p : X → Run Y} (h : Checked F p) (x : X) (z : (p x).2 = 0) :
    ∃ f : X → Y, Move F f ∧ p = fun y => ret (f y) := by
  induction h with
  | value v => exact ⟨_,v,rfl⟩
  | observe e =>
    obtain ⟨_,v,eq⟩ := e.zero_cost x z
    exact ⟨_,.take e.scalar v,eq⟩
  | input v _ ih =>
    obtain ⟨_,q,rfl⟩ := ih _ z
    exact ⟨_,.comp v q,rfl⟩
  | output _ v ih =>
    obtain ⟨_,q,rfl⟩ := ih _ z
    exact ⟨_,.comp q v,rfl⟩
  | frame _ ih =>
    obtain ⟨_,q,rfl⟩ := ih _ z
    exact ⟨_,.split .arg q,rfl⟩
  | exchangeCell =>
    unfold Cost.exchangeCell at z
    split at z <;> cases z
  | alloc | extend => simp [Cost.alloc,Cost.extend] at z
  | loop => exact False.elim ((Nat.ne_of_gt loop_pos) z)
  | repeatUntil => exact False.elim ((Nat.ne_of_gt until_pos) z)
  | branch | bind | invoke | pipe | write | edit | update | store | fresh | sparseWrite
  | newArray | appendCell => cases z

end GMP.Cost

/-!
## Observing an array while hiding one address

We quantify over all observational relations respecting scalars,
products and arrays. Visible coordinates include every position
other than the one under study. These relations are auxiliary
interpretations, never hypotheses of the solver statement.
-/

namespace GMP.Cost.Independence

variable {F X Y Z W : Type} {i : ℕ}

/-- A relational interpretation of the workspace in which one array
index may be hidden. Array lengths and scalars remain visible. -/
structure Mask (F : Type) (i : ℕ) where
  visible : ℕ → Prop
  other : ∀ j, j ≠ i → visible j
  rel : ∀ {X : Type}, X → X → Prop
  same : ∀ {X : Type} (x : X), rel x x
  scalar : ∀ {X : Type} {x y : X}, Scalar F X → rel x y → x = y
  sparse : ∀ {x y : Sparse}, rel x y → x = y
  tuple : ∀ {X Y : Type} {x y : X × Y},
    rel x y ↔ rel x.1 y.1 ∧ rel x.2 y.2
  cells : ∀ {X : Type} {a b : Array X},
    rel a b ↔ (a.size = b.size ∧
      ∀ j, visible j → ∀ ha : j < a.size, ∀ hb : j < b.size, rel a[j] b[j])

namespace Mask

/-- Every field and index admits the interpretation seeing all coordinates. -/
def full (F : Type) (i : ℕ) : Mask F i where
  visible := fun _ => True
  other := fun _ _ => trivial
  rel := Eq
  same := fun _ => rfl
  scalar := fun _ h => h
  sparse := id
  tuple := by
    intro X Y x y
    exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
  cells := by
    intro X a b
    constructor
    · rintro rfl
      exact ⟨rfl,fun _ _ _ _ => rfl⟩
    intro h
    exact Array.ext h.1 (fun j ha hb => h.2 j trivial ha hb)

variable (m : Mask F i)

theorem pair {x x' : X} {y y' : Y} (u : m.rel x x') (v : m.rel y y') :
    m.rel (x,y) (x',y') := m.tuple.mpr ⟨u,v⟩

theorem left {x y : X × Y} (u : m.rel x y) : m.rel x.1 y.1 := (m.tuple.mp u).1
theorem right {x y : X × Y} (u : m.rel x y) : m.rel x.2 y.2 := (m.tuple.mp u).2
theorem nat {x y : ℕ} (u : m.rel x y) : x = y := m.scalar .index u
theorem bit {x y : Bool} (u : m.rel x y) : x = y := m.scalar .bit u
theorem field {x y : F} (u : m.rel x y) : x = y := m.scalar .field u
theorem size {x y : Array X} (u : m.rel x y) : x.size = y.size := (m.cells.mp u).1

theorem view {p : X → Y} (h : View F p) {x y : X} (u : m.rel x y) :
    m.rel (p x) (p y) := by
  induction h with
  | arg => exact u
  | lit => exact m.same _
  | fst _ h => exact m.left (h u)
  | snd _ h => exact m.right (h u)
  | pair _ _ p q => exact m.pair (p u) (q u)
  | comp _ _ p q => exact q (p u)

theorem move {p : X → Y} (h : Move F p) {x y : X} (u : m.rel x y) :
    m.rel (p x) (p y) := by
  induction h with
  | arg => exact u
  | save _ v => exact m.pair u (m.view v u)
  | take _ v => exact m.view v u
  | fst => exact m.left u
  | snd => exact m.right u
  | swap => exact m.pair (m.right u) (m.left u)
  | assoc => exact m.pair (m.left (m.left u)) (m.pair (m.right (m.left u)) (m.right u))
  | unassoc => exact m.pair (m.pair (m.left u) (m.left (m.right u))) (m.right (m.right u))
  | split _ _ p q => exact m.pair (p (m.left u)) (q (m.right u))
  | comp _ _ p q => exact q (p u)

end Mask
end GMP.Cost.Independence

/-!
## Hidden addresses under scalar access and movement of references
-/

namespace GMP.Cost.Independence

variable {F X Y Z W : Type} {i : ℕ}

namespace Mask

variable (m : Mask F i) {a b : Array X} {x y : X} {j : ℕ}

theorem read (h : m.rel a b) (ne : j ≠ i) (d : m.rel x y) :
    m.rel (a[j]?.getD x) (b[j]?.getD y) := by
  by_cases e : j < a.size
  · have e' := e.trans_eq (m.size h)
    simp only [Array.getElem?_eq_getElem e,Array.getElem?_eq_getElem e',Option.getD_some]
    exact (m.cells.mp h).2 _ (m.other _ ne) e e'
  have e' := (m.size h).symm.trans_le (Nat.le_of_not_lt e)
  simp only [Array.getElem?_eq_none (Nat.le_of_not_lt e),Array.getElem?_eq_none e',
    Option.getD_none]
  exact d

theorem write (h : m.rel a b) (d : m.rel x y) (j : ℕ) :
    m.rel (a.setIfInBounds j x) (b.setIfInBounds j y) := by
  apply m.cells.mpr
  refine ⟨by simp only [Array.size_setIfInBounds,m.size h],?_⟩
  intro k ne p q
  simp only [Array.size_setIfInBounds] at p q
  rw [Array.getElem_setIfInBounds p,Array.getElem_setIfInBounds q]
  split
  · exact d
  exact (m.cells.mp h).2 _ ne p q

theorem push (h : m.rel a b) (d : m.rel x y) :
    m.rel (a.push x) (b.push y) := by
  apply m.cells.mpr
  refine ⟨by simp only [Array.size_push,m.size h],?_⟩
  intro k ne p q
  rw [Array.getElem_push,Array.getElem_push]
  have s := m.size h
  split <;> split
  · exact (m.cells.mp h).2 _ ne _ _
  · omega
  · omega
  exact d

theorem exchange (h : m.rel a b) (d : m.rel x y) (ne : j ≠ i)
    (ha : j < a.size) (hb : j < b.size) :
    m.rel (a.set j x ha,a[j]) (b.set j y hb,b[j]) := by
  refine m.pair ?_ ((m.cells.mp h).2 _ (m.other _ ne) ha hb)
  have w := m.write h d j
  simpa only [Array.setIfInBounds,ha,hb,dite_eq_left] using w

end Mask
end GMP.Cost.Independence

/-!
## Bounding address dependence by load events

Count only loads, even for executions dominated by arithmetic or
control flow. Away from a finite support the entire event sequence
is unchanged, including guards, early exits and the final cost.
-/

namespace GMP.Cost.Independence

open GMP.Execution

variable {F X Y Z W : Type} {i : ℕ}

def loads : List Event → ℕ
  | [] => 0
  | .load :: l => loads l + 1
  | _ :: l => loads l

theorem loads_append (l r : List Event) : loads (l ++ r) = loads l + loads r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons e l ih =>
    cases e <;> simp only [List.cons_append,loads,ih]
    omega

theorem loads_le (l : List Event) : loads l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih => cases e <;> simp only [List.length_cons,loads] <;> omega

def Mask.agree (m : Mask F i) (x y : Log X) : Prop := m.rel x.1 y.1 ∧ x.2 = y.2

theorem Mask.refl (m : Mask F i) (x : Log X) : m.agree x x := ⟨m.same _,rfl⟩

def Paid (F : Type) (p : X → Log Y) (x : X) :=
  ∃ s : Finset ℕ, s.card ≤ loads (p x).2 ∧
    ∀ i ∉ s, ∀ m : Mask F i, ∀ y, m.rel x y → m.agree (p x) (p y)

def Safe (F : Type) (p : X → Log Y) := ∀ x, Paid F p x

namespace Safe

variable {p : X → Log Y}

theorem free (h : ∀ {i} (m : Mask F i) {x y}, m.rel x y → m.agree (p x) (p y)) :
    Safe F p := by
  intro x
  exact ⟨∅,by simp,fun _ _ m _ a => h m a⟩

theorem single (j : X → ℕ) (pos : ∀ x, 0 < loads (p x).2)
    (h : ∀ {i} (m : Mask F i) {x y}, m.rel x y → j x ≠ i → m.agree (p x) (p y)) :
    Safe F p := by
  intro x
  refine ⟨{j x},by rw [Finset.card_singleton]; exact pos x,?_⟩
  intro i ne m y u
  exact h m u (Ne.symm (by simpa using ne))

theorem input {a : W → X} (h : Safe F p)
    (f : ∀ {i} (m : Mask F i) {x y}, m.rel x y → m.rel (a x) (a y)) :
    Safe F (fun z => p (a z)) := by
  intro z
  obtain ⟨s,small,ok⟩ := h (a z)
  exact ⟨s,small,fun i hi m y u => ok i hi m (a y) (f m u)⟩

theorem output {a : Y → Z} (h : Safe F p)
    (f : ∀ {i} (m : Mask F i) {x y}, m.rel x y → m.rel (a x) (a y)) :
    Safe F (fun z => post (p z) a) := by
  intro z
  obtain ⟨s,small,ok⟩ := h z
  refine ⟨s,small,?_⟩
  intro i hi m y u
  have t := ok i hi m y u
  exact ⟨f m t.1,t.2⟩

theorem frame (h : Safe F p) : Safe F (carry (W := W) p) := by
  intro z
  obtain ⟨s,small,ok⟩ := h z.2
  refine ⟨s,small,?_⟩
  intro i hi m y u
  have t := ok i hi m y.2 (m.right u)
  exact ⟨m.pair (m.left u) t.1,t.2⟩

theorem bind {q : X × Y → Log Z} (h : Safe F p) (k : Safe F q) :
    Safe F (fun x => Execution.join (p x) (fun y => q (x,y))) := by
  intro x
  obtain ⟨s,small,l⟩ := h x
  obtain ⟨t,low,r⟩ := k (x,(p x).1)
  refine ⟨s ∪ t,(Finset.card_union_le s t).trans ?_,?_⟩
  · simp only [Execution.join,loads_append,loads]
    exact Nat.add_le_add small low
  intro i hi m y u
  have a := l i (fun b => hi (Finset.mem_union_left _ b)) m y u
  have b := r i (fun b => hi (Finset.mem_union_right _ b)) m (y,(p y).1) (m.pair u a.1)
  exact ⟨b.1,by simp only [Execution.join,a.2,b.2]⟩

theorem pipe {q : Y → Log Z} (h : Safe F p) (k : Safe F q) :
    Safe F (fun x => Execution.join (p x) q) :=
  h.bind (k.input (a := Prod.snd) (fun m => m.right))

theorem branch {b : X → Log Bool} {p q : X → Log Y}
    (test : Safe F b) (yes : Safe F p) (no : Safe F q) :
    Safe F (fun x => choose (b x) (fun _ => p x) (fun _ => q x)) := by
  intro x
  let f := fun z => if (b x).1 then p z else q z
  obtain ⟨s,a,hs⟩ := test x
  have pick : Safe F f := by unfold f; cases (b x).1 <;> first | exact yes | exact no
  obtain ⟨t,low,ht⟩ := pick x
  refine ⟨s ∪ t,(Finset.card_union_le s t).trans ?_,?_⟩
  · simp only [choose,loads_append,loads]
    exact Nat.add_le_add a low
  intro i hi m y u
  have l := hs i (fun z => hi (Finset.mem_union_left _ z)) m y u
  have r := ht i (fun z => hi (Finset.mem_union_right _ z)) m y u
  have eq := m.bit l.1
  simp only [choose,← eq]
  exact ⟨r.1,congrArg₂ List.append l.2 (congrArg (List.cons Event.guard) r.2)⟩

end Safe
end GMP.Cost.Independence

namespace GMP.Cost.Independence.Safe

open GMP.Execution

variable {F X Y Z W : Type}

theorem term [Field F] [DecidableEq F] (e : Term F X Y) : Safe F e.eval := by
  induction e with
  | value _ v => exact free fun m _ _ u => ⟨m.view v u,rfl⟩
  | idx _ a b =>
    apply free
    intro i m x y u
    simp only [Term.eval,m.nat (m.view a u),m.nat (m.view b u)]
    exact m.refl _
  | field _ a b =>
    apply free
    intro i m x y u
    simp only [Term.eval,m.field (m.view a u),m.field (m.view b u)]
    exact m.refl _
  | zero a =>
    apply free
    intro i m x y u
    simp only [Term.eval,m.field (m.view a u)]
    exact m.refl _
  | neg a =>
    apply free
    intro i m x y u
    simp only [Term.eval,m.bit (m.view a u)]
    exact m.refl _
  | conj a b | disj a b =>
    apply free
    intro i m x y u
    simp only [Term.eval,m.bit (m.view a u),m.bit (m.view b u)]
    exact m.refl _
  | @read X Y a j d _ av jv dv =>
    apply single j
    · exact fun _ => Nat.one_pos
    intro i m x y u ne
    simp only [Term.eval,← m.nat (m.view jv u)]
    exact ⟨m.read (m.view av u) ne (m.view dv u),rfl⟩
  | sparse =>
    apply free
    intro i m x y u
    rw [Prod.ext (m.sparse (m.left u)) (m.nat (m.right u))]
    exact m.refl _
  | size a =>
    apply free
    intro i m x y u
    simp only [Term.eval,m.size (m.view a u)]
    exact m.refl _
  | branch _ _ _ b p q => exact branch b p q
  | bind _ _ p q => exact bind p q
  | @input X Y Z w a _ q => exact input (a := w) q (fun m => m.view a)

/-!
## Finite supports for bounded loops with and without early exits
-/

theorem loop_from {p : ℕ × X → Log X} (h : Safe F p) (n j : ℕ) :
    Safe F (repeatFrom p n j) := by
  induction n generalizing j with
  | zero => exact free fun _ _ _ u => ⟨u,rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨s,a,hs⟩ := h (j,x)
    obtain ⟨t,b,ht⟩ := ih (j+1) (p (j,x)).1
    refine ⟨s ∪ t,(Finset.card_union_le s t).trans ?_,?_⟩
    · simp only [repeatFrom,loads_append,loads]
      exact Nat.add_le_add a b
    intro i hi m y u
    have l := hs i (fun z => hi (Finset.mem_union_left _ z)) m (j,y) (m.pair (m.same _) u)
    have r := ht i (fun z => hi (Finset.mem_union_right _ z)) m _ l.1
    exact ⟨r.1,by simp only [repeatFrom,l.2,r.2]⟩

theorem until_from {p : ℕ × X → Log (X × Bool)} (h : Safe F p) (n j : ℕ) :
    Safe F (stopFrom p n j) := by
  induction n generalizing j with
  | zero => exact free fun _ _ _ u => ⟨u,rfl⟩
  | succ n ih =>
    intro x
    obtain ⟨s,a,hs⟩ := h (j,x)
    cases e : (p (j,x)).1.2 with
    | true =>
      refine ⟨s,?_,?_⟩
      · simp only [stopFrom,e,ite_true,loads,loads_append]
        exact a
      intro i hi m y u
      have l := hs i hi m (j,y) (m.pair (m.same _) u)
      have eq := (m.bit (m.right l.1)).symm.trans e
      simp only [stopFrom,e,eq,ite_true]
      exact ⟨m.left (x := (p (j,x)).1) (y := (p (j,y)).1) l.1,by simp only [l.2]⟩
    | false =>
      obtain ⟨t,b,ht⟩ := ih (j+1) (p (j,x)).1.1
      refine ⟨s ∪ t,(Finset.card_union_le s t).trans ?_,?_⟩
      · simp only [stopFrom,e,Bool.false_eq_true,ite_false,loads,loads_append]
        exact Nat.add_le_add a b
      intro i hi m y u
      have l := hs i (fun z => hi (Finset.mem_union_left _ z)) m (j,y) (m.pair (m.same _) u)
      have r := ht i (fun z => hi (Finset.mem_union_right _ z)) m _ (m.left l.1)
      have eq := (m.bit (m.right l.1)).symm.trans e
      simp only [stopFrom,e,eq,Bool.false_eq_true,ite_false]
      exact ⟨r.1,by simp only [l.2,r.2]⟩

theorem parameter {p : ℕ → X → Log Y} {n : X → ℕ}
    (len : View F n) (h : ∀ j, Safe F (p j)) :
    Safe F (fun x => p (n x) x) := by
  intro x
  obtain ⟨s,a,hs⟩ := h (n x) x
  refine ⟨s,a,?_⟩
  intro i hi m y u
  dsimp only
  rw [← m.nat (m.view len u)]
  exact hs i hi m y u

end GMP.Cost.Independence.Safe

/-!
## The same addresses work for the answer and for the full trace
-/

namespace GMP.Cost.Independence

open GMP.Execution

variable {F X Y Z W : Type}

namespace Safe

theorem exchange : Safe F (Execution.exchange (X := X)) := by
  apply single Prod.fst
  · intro x
    unfold Execution.exchange
    split <;> exact Nat.succ_pos _
  intro i m x y u ne
  have j := m.nat (m.left u)
  have a := m.left (m.right u)
  have d := m.right (m.right u)
  have eq := m.size a
  unfold Execution.exchange
  rw [← j]
  split
  next ha =>
    have hb := ha.trans_eq eq
    rw [dite_eq_left hb]
    exact ⟨m.exchange a d ne ha hb,rfl⟩
  next ha =>
    have hb : ¬ x.1 < y.2.1.size := by rwa [← eq]
    rw [dite_eq_right hb]
    exact ⟨m.right u,rfl⟩

theorem procedure [Field F] [DecidableEq F] (p : Procedure F X Y) : Safe F p.eval := by
  induction p with
  | value v => exact free fun m _ _ u => ⟨m.move v u,rfl⟩
  | observe e => exact term e
  | @input X Y Z w v _ q => exact input (a := w) q (fun m => m.move v)
  | @output X Y Z w _ v p => exact output (a := w) p (fun m => m.move v)
  | frame _ p => exact p.frame
  | branch e _ _ p q => exact branch (term e) p q
  | bind e _ q => exact bind (term e) q
  | @invoke X W Y Z w _ v _ _ p q => exact bind (p.input (a := w) (fun m => m.view v)) q
  | pipe _ _ p q => exact pipe p q
  | alloc s n v =>
    apply free
    intro i m x y u
    simp only [Procedure.eval,m.nat (m.view n u),m.scalar s (m.view v u)]
    exact m.refl _
  | extend s n v =>
    apply free
    intro i m x y u
    simp only [Procedure.eval,m.nat (m.view n u),m.scalar s (m.view v u)]
    exact ⟨m.pair u (m.same _),rfl⟩
  | update _ a j v =>
    apply free
    intro i m x y u
    simp only [Procedure.eval,m.nat (m.view j u)]
    have e := m.move a u
    exact ⟨m.pair (m.left e) (m.write (m.right e) (m.view v u) _),rfl⟩
  | store _ a j v =>
    apply free
    intro i m x y u
    simp only [Procedure.eval,m.nat (m.view j u)]
    exact ⟨m.write (m.move a u) (m.view v u) _,rfl⟩
  | reserve =>
    apply free
    intro i m x y u
    rw [m.nat u]
    exact m.refl _
  | sparseWrite =>
    apply free
    intro i m x y u
    rw [Prod.ext (m.sparse (m.left u)) (m.scalar (.pair .index .index) (m.right u))]
    exact m.refl _
  | fresh => exact free fun m _ _ _ => m.refl (Execution.fresh ())
  | append => exact free fun m _ _ h => ⟨m.push (m.left h) (m.right h),rfl⟩
  | exchange => exact exchange
  | @loop X n v p hp =>
    exact parameter (p := fun l => repeatFrom p.eval l 0) v (fun l => loop_from hp l 0)
  | @untilFlag X n v p hp =>
    exact parameter (p := fun l => stopFrom p.eval l 0) v (fun l => until_from hp l 0)

/-- The event trace accounts for both result and cost, on every input.
For each execution one support of size at most the number of loads
suffices simultaneously for all admissible observational relations. -/
theorem checked [Field F] [DecidableEq F] {p : X → Run Y} (h : Checked F p) :
    ∃ c : Procedure F X Y, (∀ x, erase (c.eval x) = p x) ∧ Safe F c.eval := by
  obtain ⟨c,eq⟩ := Execution.checked_iff.mp h
  exact ⟨c,eq,procedure c⟩

end Safe

variable [Field F] [DecidableEq F]

/-- Changing one hidden coordinate outside the support keeps both the
scalar answer and the full list of primitive events. The statement
quantifies over all masking relations satisfying the structural laws. -/
theorem support (p : Procedure F (Array X) Y) (s : Scalar F Y) (a : Array X) :
    ∃ I : Finset ℕ, I.card ≤ loads (p.eval a).2 ∧
      loads (p.eval a).2 ≤ (p.measured a).2 ∧
      ∀ i ∉ I, ∀ m : Mask F i, ¬m.visible i → ∀ b : Array X, a.size = b.size →
        (∀ j, j ≠ i → ∀ ha : j < a.size, ∀ hb : j < b.size, a[j] = b[j]) →
          p.eval a = p.eval b := by
  obtain ⟨I,small,law⟩ := Safe.procedure p a
  refine ⟨I,small,loads_le _,?_⟩
  intro i hi m hidden b len unchanged
  have rel : m.rel a b := by
    refine m.cells.mpr ⟨len,?_⟩
    intro j vis x y
    have ne : j ≠ i := fun e => hidden (e ▸ vis)
    rw [unchanged j ne x y]
    exact m.same _
  have r := law i hi m b rel
  exact Prod.ext (m.scalar s r.1) r.2

theorem empty (p : Procedure F X Y) (x : X) (h : (p.eval x).2 = []) :
    ∃ f : X → Y, Move F f ∧ ∀ y, p.eval y = (f y,[]) := by
  obtain ⟨f,m,eq⟩ := p.sound.zero_cost x (by simp [Procedure.measured,erase,h])
  refine ⟨f,m,?_⟩
  intro y
  have run := congrFun eq y
  have result : (p.eval y).1 = f y := congrArg Prod.fst run
  have nil : (p.eval y).2.length = 0 := congrArg Prod.snd run
  exact Prod.ext result (List.length_eq_zero_iff.mp nil)

end GMP.Cost.Independence

