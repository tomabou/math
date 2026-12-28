import GMP.Near.Radix.Position
import GMP.Near.Cascade.Binary
import GMP.Near.Replay.Coherent

/-!
# One sorted register of marker intervals

The fields in a record are the rectangle, first rank, past rank,
and boundary name. Repeated records are allowed. At a fixed
rectangle two nonidentical windows never overlap.
-/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep load)
open GMP.Near.Cascade

abbrev Records := Array Radix.Key
abbrev Header := ℕ × ℕ × ℕ
abbrev Source := Header × Records
abbrev Table := Source × Array ℕ
abbrev Query := ℕ × ℕ
abbrev Input := Table × Query

variable {L : Table} {q : Query} {p i j : ℕ} {u v : Radix.Key}


def record (z : Source × ℕ) : Radix.Key := z.1.2[z.2]?.getD (0,0,0,0)
def digit (L : Table) := L.1.1.2.1
def count (L : Table) := L.1.1.1
def depth (L : Table) := L.1.1.2.2
def row (L : Table) (i : ℕ) := record (L.1,i)
def pair (L : Table) (i : ℕ) := row L (load L.2 i)
def key (z : Table × ℕ) :=
  let x := pair z.1 z.2
  digit z.1*x.1 + x.2.1
def goal (L : Table) (q : Query) := digit L*q.1+q.2

def recordCode : Formula Bit record := by fixed_formula
def keyCode : Formula Bit key := by fixed_formula

def hit (w : Radix.Key) (q : Query) := w.1 = q.1 ∧ w.2.1 ≤ q.2 ∧ q.2 < w.2.2.1

def overlap (u v : Radix.Key) :=
  u.1 = v.1 → u.2.1 ≤ v.2.1 → v.2.1 < u.2.2.1 → u = v

structure Accurate (L : Table) : Prop where
  range : ∀ i < count L, Radix.Fits (digit L) (row L i)
  order : Radix.Sorted (count L) (row L) L.2
  small : count L < 2^depth L
  disjoint : ∀ i < count L, ∀ j < count L, overlap (row L i) (row L j)

theorem Accurate.monotone (h : Accurate L) :
    MonotoneKeys (fun i => key (L,i)) (count L) := by
  intro i j le lt
  have xs := (h.range _ (h.order.valid _ (le.trans_lt lt))).2.1
  change digit L*(row L (load L.2 i)).1 + (row L (load L.2 i)).2.1 ≤
    digit L*(row L (load L.2 j)).1 + (row L (load L.2 j)).2.1
  rcases h.order.order i j le lt with low | ⟨same,first|⟨second,_⟩⟩
  · have step := Nat.mul_le_mul_left (digit L) low
    rw [Nat.mul_succ] at step
    omega
  · rw [same]
    exact Nat.add_le_add_left first.le _
  rw [same,second]

end GMP.Near.Markers

/-! # A stabbing query reduces to one predecessor -/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep load)
open GMP.Near.Cascade

variable {L : Table} {q : Query} {p i j : ℕ} {u v : Radix.Key}


def sectionAt (L : Table) (q : Query) (p : ℕ) :=
  Prefix (fun i => key (L,i)) (count L) (goal L q) p

theorem inside {B : ℕ} (_u₀ : u.2.1 < B) (v₀ : v.2.1 < B)
    (s : hit u q) (low : B*u.1+u.2.1 ≤ B*v.1+v.2.1)
    (high : B*v.1+v.2.1 ≤ B*q.1+q.2) (small : q.2 < B) (clear : overlap u v) :
    u = v := by
  have e := s.1
  have same : u.1 = v.1 := by
    rcases lt_trichotomy u.1 v.1 with lt|eq|gt
    · have t := Nat.mul_le_mul_left B lt
      rw [Nat.mul_succ,e] at t
      omega
    · exact eq
    have t := Nat.mul_le_mul_left B gt
    rw [Nat.mul_succ] at t
    omega
  rw [← same] at low high
  rw [e] at high
  exact clear same (Nat.le_of_add_le_add_left low)
    ((Nat.le_of_add_le_add_left high).trans_lt s.2.2)

theorem found (h : Accurate L) (s : sectionAt L q p)
    (hi : i < count L) (mark : hit (row L i) q) :
    0 < p ∧ pair L (p-1) = row L i := by
  obtain ⟨j,hj,e⟩ := h.order.onto i hi
  have first : key (L,j) = digit L*(row L i).1+(row L i).2.1 := by rw [key,pair,e]
  have le := (s.iff _ hj).mpr (by rw [first,mark.1]; exact Nat.add_le_add_left mark.2.1 _)
  have len := s.length
  have fin : p-1 < count L := by omega
  have valid := h.order.valid _ fin
  have past : key (L,j) ≤ key (L,p-1) := h.monotone (by omega) fin
  rw [first] at past
  have less := (s.iff _ fin).mp (by omega)
  have bound := (h.range i hi).2.2.1
  exact ⟨by omega,(inside (h.range i hi).2.1 (h.range _ valid).2.1 mark past less
    (mark.2.2.trans bound) (h.disjoint i hi _ valid)).symm⟩

end GMP.Near.Markers

/-!
# The charged marker lookup

If no marker was issued for the given window, name one is a
harmless default. No actual query is required to use it.
-/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep load)
open GMP.Near.Cascade

variable {L : Table} {q : Query} {p i j : ℕ} {u v : Radix.Key}

open GMP.Near.Cascade.Binary

def answer (z : Input × ℕ) :=
  let w := pair z.1.1 (z.2-1)
  if decide (0 < z.2) && decide (w.1=z.1.2.1) && decide (w.2.1 ≤ z.1.2.2)
      && decide (z.1.2.2 < w.2.2.1) then w.2.2.2 else 1

def target (z : Input) := (goal z.1 z.2,count z.1,depth z.1)
def readKey (z : Input × ℕ) := key (z.1.1,z.2)

def answerCode : Formula Bit answer := by fixed_formula
def targetCode : Formula Bit target := by fixed_formula
def readKeyCode : Formula Bit readKey :=
  Formula.focus (h := fun z : Input × ℕ => (z.1.1,z.2)) (by certify_cost) keyCode

def seek := Fixed.pass targetCode.run (binary readKeyCode)
def get (z : Input) :=
  Cost.bind (seek z) fun p => Cost.bind (answerCode.run (z,p)) ret

theorem checkedSeek : Checked Bit (fun z => keep z (seek z)) :=
  checkedCompute targetCode (checkedBinary readKeyCode)

theorem checkedGet : Checked Bit (fun z => keep z (get z)) :=
  Replay.checkedVia checkedSeek answerCode

structure Responds (L : Table) (q : Query) (x : ℕ) : Prop where
  found : ∀ i < count L, hit (row L i) q → x = (row L i).2.2.2
  absent : (∀ i < count L, ¬hit (row L i) q) → x = 1

theorem answer_spec (h : Accurate L) (s : sectionAt L q p) :
    Responds L q (answer ((L,q),p)) := by
  constructor
  · intro i hi w
    obtain ⟨pos,e⟩ := found h s hi w
    simp [answer,pos,e,w.1,w.2.1,w.2.2]
  intro miss
  simp only [answer,Bool.and_eq_true,decide_eq_true_eq]
  split
  next yes =>
    have len := s.length
    have pos := yes.1.1.1
    exact (miss _ (h.order.valid (p-1) (by omega)) ⟨yes.1.1.2,yes.1.2,yes.2⟩).elim
  rfl

theorem get_spec : ∃ C : ℕ, ∀ {L}, Accurate L → ∀ q,
    Responds L q (get (L,q)).1 ∧ (get (L,q)).2 ≤ C*(depth L+1) := by
  obtain ⟨A,run⟩ := binary_spec readKeyCode
  obtain ⟨B,start⟩ := targetCode.bounded
  obtain ⟨D,stop⟩ := answerCode.bounded
  refine ⟨A+B+D+4,?_⟩
  intro L h q
  obtain ⟨s,c⟩ := run (L,q) (count L) (goal L q) (depth L) h.monotone h.small
  have := start (L,q)
  have := stop ((L,q),(binary readKeyCode ((L,q),goal L q,count L,depth L)).1)
  simp only [get,seek,Fixed.pass,Cost.bind,ret,targetCode.value,target,answerCode.value]
  refine ⟨answer_spec h s,?_⟩
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

end GMP.Near.Markers

/-! # Building the marker table in linear time after reading the names -/

namespace GMP.Near.Markers

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep load)
open GMP.Near.Cascade

variable {L : Table} {q : Query} {p i j : ℕ} {u v : Radix.Key}


def sort (z : Source) :=
  keep z (Radix.sort z.1.1 z.1.2.1 (fun i => recordCode.run (z,i)))

theorem checkedSort : Checked Bit sort :=
  Radix.checkedSort (n := fun z : Source => z.1.1) (B := fun z => z.1.2.1)
    (f := fun z i => recordCode.run (z,i)) (.fst (.fst .arg)) (.fst (.snd (.fst .arg)))
    recordCode.check

structure Proper (s : Source) : Prop where
  range : ∀ i < s.1.1, Radix.Fits s.1.2.1 (record (s,i))
  small : s.1.1 < 2^s.1.2.2
  clear : ∀ i < s.1.1, ∀ j < s.1.1, overlap (record (s,i)) (record (s,j))

attribute [local irreducible] Radix.sort

theorem sort_spec : ∃ C : ℕ, ∀ {z}, Proper z →
    (sort z).1.1 = z ∧ Accurate (sort z).1 ∧
      (sort z).2 ≤ C*(z.1.1+z.1.2.1+1) := by
  obtain ⟨A,t⟩ := recordCode.bounded
  refine ⟨8*A+119,?_⟩
  intro z h
  obtain ⟨a,c⟩ := Radix.sort_spec (key := fun i => record (z,i))
    (f := fun i => recordCode.run (z,i)) (c := A) h.range
    (fun i _ => ⟨recordCode.value _,t _⟩)
  refine ⟨rfl,⟨h.range,a,h.small,h.clear⟩,c.trans ?_⟩
  rw [Nat.mul_succ (8*A+119) (z.1.1+z.1.2.1),Nat.mul_add (8*A+119),Nat.mul_comm z.1.1]
  have := Nat.mul_le_mul_right z.1.2.1 (show 44 ≤ 8*A+119 by omega)
  omega

end GMP.Near.Markers
