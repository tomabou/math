import GMP.Near.Replay.Locate
import GMP.Near.Replay.Roll
import GMP.Near.Contact.Match
import GMP.Near.Bins.Rows

/-!
# The input of one replay

One record for each selected pivot slot supplies four upper and
four lower ranks. Each slot also has room for a new third-point
record. Unused records have four equal ranks. The last array is the
initial table on pivot slots, including any exceptional contacts.
-/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode
open GMP.Near.Bins (axis)

abbrev Ranks := Array Radix.Key
abbrev Sheet := ℕ × Ranks × Ranks × Ranks × Array Bit
abbrev Index := Array ℕ

def top (d : Sheet) (i : ℕ) := Short.pos d.2.1 i
def bot (d : Sheet) (i : ℕ) := Short.pos d.2.2.1 i
def extra (d : Sheet) (i : ℕ) := Short.pos d.2.2.2.1 i
def pivot (d : Sheet) := squareOf (2*d.1) d.2.2.2.2

def width (d : Sheet) := 24*d.1

def cut (d : Sheet) (j : ℕ) :=
  let i := j/12
  let k := j%4
  if j%12 < 4 then axis (top d i) k
  else if j%12 < 8 then axis (bot d i) k + 1
  else axis (extra d i) k

def cutCode : Formula Bit (fun z : Sheet × ℕ => cut z.1 z.2) := by fixed_formula
def widthCode : Formula Bit width := by fixed_formula

def Covered (d : Sheet) (x : ℕ) := ∃ j < width d, cut d j = x

variable {d e : Sheet} {i j t x y : ℕ} {a : Index}

theorem covers_top (hi : i < 2*d.1) (ht : t < 4) :
    Covered d (axis (top d i) t) := by
  refine ⟨i*12+t,by unfold width; omega,?_⟩
  have q : (i*12+t) / 12 = i := by omega
  have r : (i*12+t) % 12 = t := by omega
  have s : (i*12+t) % 4 = t := by omega
  simp only [cut,q,r,s,ht,↓reduceIte]

theorem covers_bot (hi : i < 2*d.1) (ht : t < 4) :
    Covered d (axis (bot d i) t + 1) := by
  refine ⟨i*12+4+t,by unfold width; omega,?_⟩
  have q : (i*12+4+t) / 12 = i := by omega
  have r : (i*12+4+t) % 12 = 4+t := by omega
  have s : (i*12+4+t) % 4 = t := by omega
  simp only [cut,q,r,s,ite_eq_right (show ¬4+t < 4 by omega),
    ite_eq_left (show 4+t < 8 by omega)]

theorem covers_extra (hi : i < 2*d.1) (ht : t < 4) :
    Covered d (axis (extra d i) t) := by
  refine ⟨i*12+8+t,by unfold width; omega,?_⟩
  have q : (i*12+8+t) / 12 = i := by omega
  have r : (i*12+8+t) % 12 = 8+t := by omega
  have s : (i*12+8+t) % 4 = t := by omega
  simp only [cut,q,r,s,ite_eq_right (show ¬8+t < 4 by omega),
    ite_eq_right (show ¬8+t < 8 by omega)]

structure Prefix (d e : Sheet) : Prop where
  size : d.1 ≤ e.1
  old_top : ∀ i < 2*d.1, top d i = top e i
  old_bot : ∀ i < 2*d.1, bot d i = bot e i
  old_extra : ∀ i < 2*d.1, extra d i = extra e i

theorem Prefix.same (h : Prefix d e) (hj : j < width d) : cut d j = cut e j := by
  have hi : j/12 < 2*d.1 := by unfold width at hj; omega
  rw [cut,cut,h.old_top _ hi,h.old_bot _ hi,h.old_extra _ hi]

def Sorted (d : Sheet) (a : Index) := Order.Sorted (cut d) (width d) a

def order (d : Sheet) := Cost.bind (widthCode.run d) fun n => Order.sort cutCode (d,n)

theorem checkedOrder : Checked Bit (fun d => keep d (order d)) :=
  letKeep widthCode.check (.output (Order.checkedSort cutCode) (.split .fst .arg))

theorem order_spec : ∃ C : ℕ, ∀ d, Sorted d (order d).1 ∧
    (order d).2 ≤ C*(width d+1)^2 := by
  obtain ⟨A,s⟩ := Order.sort_spec cutCode
  obtain ⟨B,t⟩ := widthCode.bounded
  refine ⟨B+A+1,?_⟩
  intro d
  obtain ⟨u,v⟩ := s d (width d)
  simp only [order,Cost.bind,widthCode.value]
  have h : 0 < (width d+1)^2 := by positivity
  have b := Nat.mul_le_mul_left B h
  have := t d
  rw [Nat.add_mul,Nat.add_mul]
  exact ⟨u,by omega⟩

end GMP.Near.Replay

/-! # One token against four tokens in the opposite orientation -/

namespace GMP.Near.Replay

open GMP.Queries.Digit GMP.Near.Fixed GMP.Tour
open GMP.Near.Bins (axis)
open GMP.Reduction.ArrayCode (load)

def bit (v : Bool × ℕ × ℕ) := Tour.cmp v.1 v.2.1 v.2.2

def single (v : Bool × Radix.Key × ℕ) :=
  let b := v.1
  let r := v.2.1
  let x := v.2.2
  plus (bit (b,r.1,x),plus (bit (b,r.2.1,x),
    plus (bit (b,r.2.2.1,x),plus (bit (b,r.2.2.2,x),0))))

def bitCode : Formula Bit bit := by fixed_formula
def singleCode : Formula Bit single := by fixed_formula [plusCode,bitCode]

theorem single_eq (rev : Bool) (r : Radix.Key) (x : ℕ) :
    single (rev,r,x) = Tour.test rev id (Short.four r) x := rfl

def raw (x y : Radix.Key) := Tour.query false id (Short.four y) (Short.four x)

theorem touch (p : Tour.Points) (x y : Near.Contact.Words) :
    raw (Near.Contact.ranked (p,x)) (Near.Contact.ranked (p,y)) =
      Cords.touch (Tour.rankAt p) y x := rfl

def one (v : Radix.Key × Radix.Key) :=
  let x := v.1
  let y := v.2
  plus (single (false,y,x.1),plus (single (false,y,x.2.1),
    plus (single (false,y,x.2.2.1),plus (single (false,y,x.2.2.2),0))))

def oneCode : Formula Bit one := by fixed_formula [plusCode,singleCode]

theorem one_eq (x y : Radix.Key) : one (x,y) = raw x y := rfl

theorem sum_upper (x y : Radix.Key) :
    ((Short.four x).map (fun i => single (false,y,i))).sum = raw x y := rfl

theorem sum_lower (x y : Radix.Key) :
    ((Short.four y).map (fun j => single (true,x,j))).sum = raw x y := by
  rw [raw,← Near.Contact.transpose]
  rfl

variable {d : Sheet} {i j k x y : ℕ} {a : Index}

def Same (d : Sheet) := Order.Same (cut d) (width d)

theorem same_lt (e : Same d x y) (h : Covered d k) : x < k ↔ y < k := by
  obtain ⟨l,hl,rfl⟩ := h
  exact e l hl

theorem respect (b : Bool) (r : Radix.Key)
    (v : ∀ t < 4, Tour.cmp b (axis r t) x = Tour.cmp b (axis r t) y) :
    single (b,r,x) = single (b,r,y) := by
  have e : Tour.cmp b r.1 x = Tour.cmp b r.1 y := v 0 (by decide)
  have f : Tour.cmp b r.2.1 x = Tour.cmp b r.2.1 y := v 1 (by decide)
  have g : Tour.cmp b r.2.2.1 x = Tour.cmp b r.2.2.1 y := v 2 (by decide)
  have h : Tour.cmp b r.2.2.2 x = Tour.cmp b r.2.2.2 y := v 3 (by decide)
  simp only [single,bit,e,f,g,h]

theorem upper_same (e : Same d x y) (hj : j < 2*d.1) :
    single (false,bot d j,x) = single (false,bot d j,y) := by
  apply respect
  intro t ht
  have u := same_lt e (covers_bot hj ht)
  have eq : axis (bot d j) t < x ↔ axis (bot d j) t < y := by omega
  simp [Tour.cmp,eq]

theorem lower_same (e : Same d x y) (hi : i < 2*d.1) :
    single (true,top d i,x) = single (true,top d i,y) := by
  apply respect
  intro t ht
  simp [Tour.cmp,same_lt e (covers_top hi ht)]

theorem extra_same (e : Same d x y) (hi : i < 2*d.1) :
    single (true,extra d i,x) = single (true,extra d i,y) := by
  apply respect
  intro t ht
  simp [Tour.cmp,same_lt e (covers_extra hi ht)]

end GMP.Near.Replay

/-!
# The augmented matrix

There are 2t genuine rows, 2t+1 singleton rows (including zero),
and 24t+1 interval rows. The same accounting holds for columns.
Only a singleton or interval against a genuine pivot can be
nonzero at initialization, apart from the genuine pivot table.
-/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

def base (t : ℕ) := 4*t+1
def span (t : ℕ) := 28*t+2
def unit (i j : ℕ) : Bit := if i = j+1 then 1 else 0

def component (b : Bool) (a : Index) (t i j : ℕ) (r : Radix.Key) :=
  if i < base t then unit (i-2*t) j
  else single (b,r,Order.prior (load a) (i-base t))

def matrix (d : Sheet) (a : Index) : Grid := fun i j =>
  if i < 2*d.1 then
    if j < 2*d.1 then pivot d i j else component true a d.1 j i (top d i)
  else if j < 2*d.1 then component false a d.1 i j (bot d j) else 0

def fill (z : (Sheet × Index) × ℕ) :=
  let n := span z.1.1.1
  matrix z.1.1 z.1.2 (z.2/n) (z.2%n)

def length (z : Sheet × Index) := span z.1.1 * span z.1.1
def lengthCode : Formula Bit length := by fixed_formula
def fillCode : Formula Bit fill := by fixed_formula [singleCode]
def initial := table lengthCode fillCode 0

theorem checkedInitial : Checked Bit (fun z => keep z (initial z)) :=
  checkedTable _ _ _

theorem initial_spec : ∃ C : ℕ, ∀ d a,
    Stores (span d.1) (matrix d a) (initial (d,a)).1 ∧
      (initial (d,a)).2 ≤ C*(span d.1*span d.1+1) := by
  obtain ⟨C,t⟩ := table_spec lengthCode fillCode 0
  refine ⟨C,?_⟩
  intro d a
  obtain ⟨u,v⟩ := t (d,a)
  refine ⟨stores u ?_,v⟩
  intro i hi j hj
  obtain ⟨x,y⟩ := split hi hj
  simp only [fill,x,y]

def header (v : Sheet × Index) := (v.1.1,span v.1.1)
def headerCode : Formula Bit header := by fixed_formula

def update (z : Sheet × Index) :=
  Cost.bind (headerCode.run z) fun info =>
  Cost.bind (initial z) fun u => roll (info,u)

theorem checkedUpdate : Checked Bit (fun z => keep z (update z)) := by
  have mv : Move Bit (fun z : ((Sheet × Index) × Array Bit) × (ℕ × ℕ) =>
      (z.1.1,z.2,z.1.2)) := by certify_cost
  have init : Checked Bit (fun z : (Sheet × Index) × (ℕ × ℕ) =>
      keep z.2 (keep z.1 (initial z.1))) := .input .swap (.frame checkedInitial)
  exact letKeep headerCode.check (.pipe init (.input (.comp .swap mv) (.frame checkedRoll)))

theorem update_spec : ∃ C : ℕ, ∀ d a,
    Stores (span d.1) (replay (matrix d a) d.1) (update (d,a)).1 ∧
      (update (d,a)).2 ≤ C*(d.1+1)^3 := by
  obtain ⟨A,h⟩ := initial_spec
  obtain ⟨B,t⟩ := roll_spec
  obtain ⟨D,w⟩ := headerCode.bounded
  refine ⟨D+800*(A+B)+3,?_⟩
  intro d a
  obtain ⟨u,v⟩ := h d a
  have enough : 2*d.1 ≤ span d.1 := by unfold span; omega
  obtain ⟨z,p⟩ := t u enough
  simp only [update,Cost.bind,headerCode.value,header]
  refine ⟨z,?_⟩
  have W := w (d,a)
  have sq : span d.1 * span d.1+1 ≤ 800*(d.1+1)^2 := by unfold span; nlinarith
  calc
    _ ≤ D + (A*(800*(d.1+1)^2) + (1+d.1*(B*(800*(d.1+1)^2))) + 1) + 1 := by
      have := v.trans (Nat.mul_le_mul_left A sq)
      have := p.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d.1 (Nat.mul_le_mul_left B sq)) 1)
      omega
    _ ≤ (D+800*(A+B)+3)*(d.1+1)^3 := by
      ring_nf
      omega

end GMP.Near.Replay
