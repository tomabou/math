import GMP.Near.Replay.Coherent
import GMP.Contact.Marks

/-!
# A two-search dictionary of exceptional pivot positions

A positive crest and a direction identify at most one pivot.
The sorted key is the row-major address consisting of that
label and the one-based pivot slot. No arithmetic depends on the
number of different labels outside the current rectangle.
-/

namespace GMP.Near.Pivots

open GMP.Queries.Digit
open GMP.Reduction.ArrayCode (load)
open GMP.Contact (Mark)
open GMP.Near.Replay (digit)
open GMP.Near.Cascade (Prefix)

abbrev Token := Mark × Radix.Key
abbrev Line := Array Token
abbrev Tag := ℕ × Bool

def token (a : Line) (i : ℕ) := a[i]?.getD ((0,0,false),0,0,0,0)
def tag (u : Token) : Tag := (u.1.1,u.1.2.2)
def idOf (w : Tag) := 2*w.1+w.2.toNat
def base (a : Line) (w : Tag) := (a.size+1)*idOf w
def key (a : Line) (i : ℕ) := digit (a.size+1) (i+1) (idOf (tag (token a i)))
def target (a : Line) (w : Tag) := base a w+a.size

def Unique (a : Line) :=
  ∀ i < a.size, ∀ j < a.size, 0 < (tag (token a i)).1 →
    tag (token a i) = tag (token a j) → i = j

def Sorted (a : Line) (b : Array ℕ) := Replay.Order.Sorted (key a) a.size b

variable {a : Line} {b : Array ℕ} {w : Tag} {i j p : ℕ}

theorem tag_eq {w v : Tag} (e : idOf w = idOf v) : w = v := by
  rcases w with ⟨i,b⟩
  rcases v with ⟨j,c⟩
  cases b <;> cases c <;> simp [idOf] at * <;> omega

theorem inside (hi : i < a.size) (l : base a w < key a i)
    (u : key a i ≤ target a w) :
    tag (token a i) = w ∧ key a i - base a w = i+1 := by
  have sd : idOf (tag (token a i)) = idOf w := by
    unfold target base key digit at *
    rcases lt_trichotomy (idOf (tag (token a i))) (idOf w) with lt|eq|gt
    · have e := Nat.mul_le_mul_left (a.size+1) lt
      rw [Nat.mul_succ] at e
      omega
    · exact eq
    have e := Nat.mul_le_mul_left (a.size+1) gt
    rw [Nat.mul_succ] at e
    omega
  refine ⟨tag_eq sd,?_⟩
  rw [key,digit,sd,base,Nat.add_sub_cancel]

def choose (a : Line) (b : Array ℕ) (w : Tag) (p : ℕ) :=
  if w.1 = 0 then 0 else Replay.Order.prior (load b) p - base a w

def Found (a : Line) (w : Tag) (m : ℕ) :=
  m ≤ a.size ∧ ∀ i < a.size, m = i+1 ↔ 0 < w.1 ∧ tag (token a i) = w

theorem last (s : Sorted a b) (h : Prefix (load b) a.size (target a w) p) (hp : 0 < p) :
    let x := Replay.Order.prior (load b) p
    x ≤ target a w ∧ ∃ i < a.size, x = key a i := by
  have lo := h.length
  have u : p-1 < a.size := by omega
  simp only [Replay.Order.prior,hp.ne',↓reduceIte]
  exact ⟨(h.iff _ u).mp (by omega),s.origin _ u⟩

theorem positive (s : Sorted a b) (h : Prefix (load b) a.size (target a w) p)
    (hi : i < a.size) (e : tag (token a i) = w) :
    base a w < Replay.Order.prior (load b) p := by
  obtain ⟨j,hj,q⟩ := s.covers i hi
  have val : load b j = i+1 + base a w := by rw [q,key,digit,e,base]
  have jt := (h.iff _ hj).mpr (by rw [val,target]; omega)
  have size := h.length
  have le := s.order (show j ≤ p-1 by omega) (by omega)
  rw [Replay.Order.prior,ite_eq_right (by omega : ¬ p = 0)]
  omega

theorem found (s : Sorted a b) (u : Unique a)
    (h : Prefix (load b) a.size (target a w) p) :
    Found a w (choose a b w p) := by
  by_cases off : w.1 = 0
  · simp [Found,choose,off]
  have nz : 0 < w.1 := by omega
  rw [choose,ite_eq_right off]
  let x := Replay.Order.prior (load b) p
  by_cases low : x ≤ base a w
  · change Found a w (x-base a w)
    rw [Nat.sub_eq_zero_of_le low]
    refine ⟨Nat.zero_le _,fun i hi => ⟨fun e => by omega,fun e => ?_⟩⟩
    exact (low.not_gt (positive s h hi e.2)).elim
  have hp : 0 < p := by
    by_contra! z
    simp [x,Replay.Order.prior,show p = 0 by omega] at low
  obtain ⟨up,j,hj,eq⟩ := last s h hp
  change ¬ Replay.Order.prior (load b) p ≤ base a w at low
  rw [eq] at up low ⊢
  obtain ⟨label,val⟩ := inside hj (lt_of_not_ge low) up
  rw [val]
  refine ⟨hj,fun i hi => ⟨fun same => ?_,fun same => ?_⟩⟩
  · exact ⟨nz,(show i = j by omega).symm ▸ label⟩
  have same := u _ hj _ hi (by rw [label]; exact nz) (label.trans same.2.symm)
  omega

end GMP.Near.Pivots

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep load)
open GMP.Near.Cascade.Binary (binary checkedBinary binary_spec)

abbrev Book := Line × Array ℕ
abbrev Query := Book × ℕ × Tag

def sortKey : Formula Bit (fun z : Line × ℕ => key z.1 z.2) := by fixed_formula
def lengthCode : Formula Bit (fun z : Line => z.size) := by fixed_formula

def order (a : Line) := Cost.bind (lengthCode.run a) fun n => Replay.Order.sort sortKey (a,n)
def store (a : Line) := keep a (order a)

theorem checkedStore : Checked Bit store :=
  Reduction.ArrayCode.letKeep lengthCode.check
    (.output (Replay.Order.checkedSort sortKey) (.split .fst .arg))

theorem store_spec : ∃ C : ℕ, ∀ a,
    (store a).1.1 = a ∧ Sorted a (store a).1.2 ∧ (store a).2 ≤ C*(a.size+1)^2 := by
  obtain ⟨A,h⟩ := Replay.Order.sort_spec sortKey
  obtain ⟨B,t⟩ := lengthCode.bounded
  refine ⟨A+B+1,?_⟩
  intro a
  obtain ⟨s,c⟩ := h a a.size
  simp only [store,order,Reduction.ArrayCode.keep,Cost.bind,lengthCode.value]
  refine ⟨trivial,s,?_⟩
  have pos : 0 < (a.size+1)^2 := by positivity
  have := Nat.mul_le_mul_left B pos
  have := t a
  rw [Nat.add_mul,Nat.add_mul]
  omega

def goal (z : Query) := (target z.1.1 z.2.2,z.1.1.size,z.2.1)
def item (z : Query × ℕ) := load z.1.1.2 z.2
def label (z : Query × ℕ) := choose z.1.1.1 z.1.1.2 z.1.2.2 z.2

def goalCode : Formula Bit goal := by fixed_formula
def itemCode : Formula Bit item := by fixed_formula
def labelCode : Formula Bit label := by fixed_formula

def count := Fixed.pass goalCode.run (binary itemCode)
def locate (z : Query) :=
  Cost.bind (count z) fun k => Cost.bind (labelCode.run (z,k)) ret

theorem checkedCount : Checked Bit (fun z => keep z (count z)) :=
  checkedCompute goalCode (checkedBinary itemCode)

theorem checkedLocate : Checked Bit (fun z => keep z (locate z)) :=
  Replay.checkedVia checkedCount labelCode

structure Indexed (d : Book) (h : ℕ) : Prop where
  order : Sorted d.1 d.2
  unique : Unique d.1
  bound : d.1.size < 2^h

theorem locate_spec : ∃ C : ℕ, ∀ {d h}, Indexed d h → ∀ x,
    Found d.1 x (locate (d,h,x)).1 ∧ (locate (d,h,x)).2 ≤ C*(h+1) := by
  obtain ⟨A,c⟩ := binary_spec itemCode
  obtain ⟨B,g⟩ := goalCode.bounded
  obtain ⟨D,l⟩ := labelCode.bounded
  refine ⟨A+B+D+4,?_⟩
  intro d h v x
  obtain ⟨pre,w⟩ := c (d,h,x) d.1.size (target d.1 x) h v.order.order v.bound
  have := g (d,h,x)
  have := l ((d,h,x),(binary itemCode ((d,h,x),target d.1 x,d.1.size,h)).1)
  simp only [locate,count,Fixed.pass,Cost.bind,ret,goalCode.value,goal,labelCode.value,label]
  refine ⟨found v.order v.unique pre,?_⟩
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end GMP.Near.Pivots

/-!
# Applying only the two possible singleton adjustments

Direction is that of the new face, false at the top and true
at the bottom. The mark retained in each row also gives its
own entrance or exit tag.
-/

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Contact (joinAt joinCode)
open GMP.Reduction.ArrayCode (keep)

def paired (z : Token × Token) :=
  joinAt (z.1.1,z.2.1,Replay.one (z.1.2,z.2.2))

def change (z : Bool × Token × Token) :=
  let x := if z.1 then z.2.2 else z.2.1
  let y := if z.1 then z.2.1 else z.2.2
  Replay.plus (paired (x,y),Replay.one (x.2,y.2))

def amend (z : (Line × Bool × Token) × ℕ) :=
  let t := token z.1.1 (z.2-1)
  if Replay.positive (change (z.1.2.1,z.1.2.2,t)) then z.2 else 0

def pairedCode : Formula Bit paired := by fixed_formula [joinCode,Replay.oneCode]
def changeCode : Formula Bit change := by
  fixed_formula [Replay.plusCode,Replay.oneCode,pairedCode]
def amendCode : Formula Bit amend := by fixed_formula [changeCode,Replay.positiveCode]

variable {a : Line} {k i j : ℕ} {x : Token} {b c : Bool}

def correction (a : Line) (b : Bool) (x : Token) (i : ℕ) :=
  amend ((a,b,x),i)

abbrev matchAt (x z : Token) := 0 < x.1.1 ∧ z.1.1 = x.1.1

theorem positive_eq (v : Bit) : (if Replay.positive v then (1:Bit) else 0) = v :=
  (by decide : ∀ y : Bit, (if Replay.positive y then (1:Bit) else 0) = y) v

theorem effect (b c : Bool) (found : Found a (x.1.1,c) k) (hi : i < a.size) :
    Replay.unit (correction a b x k) i =
    if matchAt x (token a i) ∧ (token a i).1.2.2 = c then change (b,x,token a i) else 0 := by
  have eq : k = i+1 ↔ matchAt x (token a i) ∧ (token a i).1.2.2 = c := by
    rw [found.2 i hi]
    simp only [tag,Prod.mk.injEq,matchAt,and_assoc]
  split
  next yes =>
    have v := eq.mpr yes
    rw [v,correction,amend]
    simp only [Nat.add_sub_cancel]
    split
    next ok =>
      simpa only [Replay.unit,ite_true,ok] using positive_eq (change (b,x,token a i))
    next no =>
      simpa only [Replay.unit,Nat.zero_ne_add_one,ite_false,ite_eq_right no] using
        positive_eq (change (b,x,token a i))
  next no =>
    have v := mt eq.mp no
    rw [correction,amend]
    split <;> simp [Replay.unit,v]

theorem limited (b c : Bool) (found : Found a (x.1.1,c) k) :
    correction a b x k ≤ a.size := by
  rw [correction,amend]
  split
  · exact found.1
  exact Nat.zero_le _

def realized (a : Line) (b : Bool) (x : Token) (i : ℕ) :=
  if b then Replay.raw (token a i).2 x.2 else Replay.raw x.2 (token a i).2

def revised (a : Line) (b : Bool) (x : Token) (i : ℕ) :=
  if b then paired (token a i,x) else paired (x,token a i)

def Active (a : Line) (b : Bool) (x : Token) (e : Replay.Pair) :=
  e.1 ≤ a.size ∧ e.2 ≤ a.size ∧ ∀ i < a.size,
    realized a b x i + Replay.adjust e i =
      if matchAt x (token a i) then revised a b x i else realized a b x i

attribute [local irreducible] correction

theorem adjustment (b : Bool) (l : Found a (x.1.1,false) i) (r : Found a (x.1.1,true) j) :
    Active a b x (correction a b x i,correction a b x j) := by
  refine ⟨limited (a := a) (k := i) (x := x) b false l,limited (a := a) (k := j) (x := x) b true r,?_⟩
  intro k hk
  have val : change (b,x,token a k) = revised a b x k + realized a b x k := by
    cases b <;> rfl
  simp only [Replay.adjust,effect (x := x) b false l hk,effect (x := x) b true r hk,val]
  by_cases h : matchAt x (token a k)
  · have eq (u v : Bit) : u + (v+u) = v := by
      rw [add_comm u (v+u),add_assoc,CharTwo.add_self_eq_zero,add_zero]
    cases turn : (token a k).1.2.2 <;> simp <;> rw [ite_eq_left h,ite_eq_left h,eq]
  simp [h]

end GMP.Near.Pivots

namespace GMP.Near.Pivots

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)

abbrev Job := Book × ℕ × Bool × Token
def question (c : Bool) (v : Job) : Query := (v.1,v.2.1,v.2.2.2.1.1,c)
def find (c : Bool) (v : Job) := locate (question c v)
def both := Fixed.both (find false) (find true)

theorem checkedFind (c : Bool) : Checked Bit (fun v => keep v (find c v)) := by
  have pre : Move Bit (fun v : Job => (v.2,question c v)) := by
    unfold question
    certify_cost
  have post : Move Bit (fun v : (ℕ × Bool × Token) × Query => (v.2.1,v.1)) := by certify_cost
  exact checkedFocus pre post (fun _ => rfl) checkedLocate

theorem checkedBoth : Checked Bit (fun v => keep v (both v)) :=
  Fixed.checkedBoth (checkedFind _) (checkedFind _)

def result (z : Job × Replay.Pair) :=
  (amend ((z.1.1.1,z.1.2.2),z.2.1),amend ((z.1.1.1,z.1.2.2),z.2.2))

def resultCode : Formula Bit result := by fixed_formula [amendCode]
def search (v : Job) :=
  Cost.bind (both v) fun y => Cost.bind (resultCode.run (v,y)) ret

theorem checkedSearch : Checked Bit (fun z => keep z (search z)) :=
  Replay.checkedVia checkedBoth resultCode

theorem search_spec : ∃ C : ℕ, ∀ {d h}, Indexed d h → ∀ b x,
    let z := search (d,h,b,x)
    Active d.1 b x z.1 ∧ z.2 ≤ C*(h+1) := by
  obtain ⟨A,s⟩ := locate_spec
  obtain ⟨B,t⟩ := resultCode.bounded
  refine ⟨2*A+B+4,?_⟩
  intro d h ok b x
  obtain ⟨u,c⟩ := s ok (x.1.1,false)
  obtain ⟨v,e⟩ := s ok (x.1.1,true)
  have := t ((d,h,b,x),(locate (d,h,x.1.1,false)).1,(locate (d,h,x.1.1,true)).1)
  simp only [search,both,Fixed.both,find,question,Cost.bind,ret,resultCode.value,result]
  refine ⟨adjustment (x := x) (a := d.1) b u v,?_⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_succ B]
  omega

end GMP.Near.Pivots
