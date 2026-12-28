import GMP.Near.Radix.Sort
import GMP.Near.Fixed.Compile
import GMP.Near.Cascade.Binary
import GMP.Near.Fixed.Tables

/-!
# A small ordered dictionary without a key-universe bound

There are linearly many entries per pivot day. An insertion costs one
pass over the current vector, even for repeated keys. Binary search
later uses the same vector.
-/

namespace GMP.Near.Replay.Order

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode
open GMP.Near.Cascade (MonotoneKeys)

def prior (f : ℕ → ℕ) (i : ℕ) := if i = 0 then 0 else f (i-1)
def place (f : ℕ → ℕ) (n x i : ℕ) :=
  let m := max (prior f i) x
  if i < n then min (f i) m else m

variable {f : ℕ → ℕ} {n i j x : ℕ} {a : Array ℕ}

theorem older (h : MonotoneKeys f n) (le : i ≤ j) (hi : j ≤ n) :
    prior f i ≤ prior f j := by
  by_cases e : i = 0
  · simp [prior,e]
  have a : j ≠ 0 := by omega
  rw [prior,prior,ite_eq_right e,ite_eq_right a]
  exact h (by omega) (by omega)

theorem sorted (h : MonotoneKeys f n) : MonotoneKeys (place f n x) (n+1) := by
  intro i j le hi
  have a := older h le (by omega)
  unfold place
  dsimp only
  by_cases lt : j < n
  · have b := h le lt
    rw [ite_eq_left (le.trans_lt lt),ite_eq_left lt]
    omega
  rw [ite_eq_right lt]
  split <;> omega

theorem hit (h : MonotoneKeys f n) (hi : i < n) :
    ∃ j < n+1, place f n x j = f i := by
  by_cases l : f i ≤ x
  · refine ⟨i,by omega,?_⟩
    simp only [place,hi,↓reduceIte]
    omega
  refine ⟨i+1,by omega,?_⟩
  simp only [place,prior,Nat.add_sub_cancel,
    Nat.succ_ne_zero,↓reduceIte]
  split
  next lt => have a : f i ≤ f (i+1) := h (Nat.le_succ i) lt; omega
  omega

theorem front (f : ℕ → ℕ) (n x : ℕ) : ∃ i < n+1, place f n x i = x := by
  have witness : ∃ i, i = n ∨ x ≤ f i := ⟨n,Or.inl rfl⟩
  let i := Nat.find witness
  have le : i ≤ n := Nat.find_min' witness (Or.inl rfl)
  have old : prior f i ≤ x := by
    by_cases h : i = 0
    · simp [prior,h]
    have u : ¬ (i-1 = n ∨ x ≤ f (i-1)) := Nat.find_min witness (show i-1 < i by omega)
    rw [prior,ite_eq_right h]
    omega
  have next : i = n ∨ x ≤ f i := Nat.find_spec witness
  refine ⟨i,by omega,?_⟩
  simp only [place,max_eq_right old]
  split <;> omega

def push (v : (Array ℕ × ℕ × ℕ) × ℕ) :=
  let i := v.2
  let b := if i = 0 then 0 else v.1.1[i-1]?.getD 0
  let x := v.1.2.2
  let m := if b ≤ x then x else b
  let d := v.1.1[i]?.getD 0
  if i < v.1.2.1 then (if d ≤ m then d else m) else m

def pushCode : Formula Bit push := by fixed_formula

theorem push_eq (a : Array ℕ) (n x i : ℕ) :
    push ((a,n,x),i) = place (load a) n x i := by
  simp only [push,place,prior,load,max_def,min_def]

structure Sorted (f : ℕ → ℕ) (n : ℕ) (a : Array ℕ) : Prop where
  order : MonotoneKeys (load a) n
  covers : ∀ i < n, ∃ j < n, load a j = f i
  origin : ∀ j < n, ∃ i < n, load a j = f i

theorem Sorted.extend {b : Array ℕ} (s : Sorted f n a)
    (e : ∀ i < n+1, load b i = place (load a) n (f n) i) : Sorted f (n+1) b := by
  constructor
  · intro i j le lt
    rw [e _ lt,e _ (le.trans_lt lt)]
    exact sorted s.order le lt
  · intro i hi
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · obtain ⟨j,hj,u⟩ := front (load a) i (f i)
      exact ⟨j,hj,(e _ hj).trans u⟩
    obtain ⟨k,hk,v⟩ := s.covers i lt
    obtain ⟨j,hj,u⟩ := hit s.order (x := f n) hk
    exact ⟨j,hj,(e _ hj).trans (u.trans v)⟩
  intro j hj
  rw [e _ hj]
  have old (i) (hi : i < n) : ∃ k < n+1, load a i = f k := by
    obtain ⟨k,hk,u⟩ := s.origin i hi
    exact ⟨k,by omega,u⟩
  have init : ∃ i < n+1, max (prior (load a) j) (f n) = f i := by
    by_cases eq : j = 0
    · exact ⟨n,by omega,by simp [prior,eq]⟩
    rw [prior,ite_eq_right eq,max_def]
    split
    · exact ⟨n,by omega,rfl⟩
    exact old (j-1) (by omega)
  unfold place
  dsimp only
  split
  next lt =>
    rw [min_def]
    split
    · exact old j lt
    exact init
  exact init

end GMP.Near.Replay.Order

namespace GMP.Near.Replay.Order

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {X : Type} {f : X × ℕ → ℕ}

def sizeCode : Formula Bit (fun z : Array ℕ × ℕ × ℕ => z.2.1+1) := by fixed_formula

def insert (p : Formula Bit f) (i : ℕ) (e : X) (a : Array ℕ) :=
  Cost.bind (p.run (e,i)) fun x => table sizeCode pushCode 0 (a,i,x)

def sort (p : Formula Bit f) (z : X × ℕ) :=
  Cost.bind (newArray (Y := ℕ) ()) fun a => loop z.2 (fun i => insert p i z.1) a

theorem checkedInsert (p : Formula Bit f) :
    Checked Bit (fun z : ℕ × (X × ℕ) × Array ℕ => keep z.2.1 (insert p z.1 z.2.1.1 z.2.2)) := by
  have pre : Move Bit (fun z : (ℕ × (X × ℕ) × Array ℕ) × ℕ =>
      (z.1.2.1,z.1.2.2,z.1.1,z.2)) := by certify_cost
  exact .bind (.input (.pair (.fst (.fst (.snd .arg))) (.fst .arg)) p.check)
    (.input pre (.frame (.output (checkedTable sizeCode pushCode 0) .snd)))

theorem checkedSort (p : Formula Bit f) : Checked Bit (fun z => keep z (sort p z)) := by
  have fill := checkedLoop (n := fun z : X × ℕ => z.2)
    (body := fun i z => insert p i z.1) (.snd .arg) (checkedInsert p)
  have start : Checked Bit (fun z : X × ℕ => keep z (newArray (Y := ℕ) ())) :=
    .input (.save .unit (.lit .unit ())) (.frame (.newArray (.scalar .index)))
  exact .pipe start fill

theorem insert_spec (p : Formula Bit f) :
    ∃ C : ℕ, ∀ {e n a}, Sorted (fun j => f (e,j)) n a →
      Sorted (fun j => f (e,j)) (n+1) (insert p n e a).1 ∧
        (insert p n e a).2 ≤ C*(n+1) := by
  obtain ⟨B,price⟩ := p.bounded
  obtain ⟨A,t⟩ := table_spec sizeCode pushCode 0
  refine ⟨B+2*A+1,?_⟩
  intro e n a h
  obtain ⟨u,v⟩ := t (a,n,f (e,n))
  have work := price (e,n)
  simp only [insert,Cost.bind,p.value]
  refine ⟨h.extend ?_,?_⟩
  · intro i hi
    rw [load,u.cell _ hi,push_eq]
    rfl
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_assoc] at v ⊢
  omega

theorem sort_spec (p : Formula Bit f) : ∃ C : ℕ, ∀ e n,
    Sorted (fun j => f (e,j)) n (sort p (e,n)).1 ∧
      (sort p (e,n)).2 ≤ C*(n+1)^2 := by
  obtain ⟨C,u⟩ := insert_spec p
  refine ⟨C+5,?_⟩
  intro e n
  have init : Sorted (fun j => f (e,j)) 0 #[] := by
    exact ⟨fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim,by simp,by simp⟩
  have step (i) (hi : i < n) a (h : Sorted (fun j => f (e,j)) i a) :
      Sorted (fun j => f (e,j)) (i+1) (insert p i e a).1 ∧
      (insert p i e a).2 ≤ C*n := by
    have q := u h
    exact ⟨q.1,q.2.trans (Nat.mul_le_mul_left _ hi)⟩
  obtain ⟨done,cost⟩ := loop_bound (Sorted (fun j => f (e,j))) init step
  simp only [sort,Cost.bind,newArray]
  refine ⟨done,?_⟩
  calc
    _ ≤ 3 + (1+n*(C*n+2)) + 1 := by omega
    _ ≤ (C+5)*(n+1)^2 := by nlinarith [Nat.zero_le (C*n)]

end GMP.Near.Replay.Order

/-! # The representative attached to a predecessor count -/

namespace GMP.Near.Replay.Order

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode
open GMP.Near.Cascade GMP.Near.Cascade.Binary

variable {f : ℕ → ℕ} {n h i j k x y : ℕ} {a : Array ℕ}

def Same (f : ℕ → ℕ) (n : ℕ) (x y : ℕ) :=
  ∀ i < n, x < f i ↔ y < f i

theorem identity (s : Sorted f n a) (l : Prefix (load a) n x i)
    (r : Prefix (load a) n y j) (e : Same f n x y) : i = j := by
  have z (k) (hk : k < n) : k < i ↔ k < j := by
    obtain ⟨v,hv,eq⟩ := s.origin k hk
    rw [l.iff k hk,r.iff k hk,eq]
    have := e v hv
    omega
  have := l.length
  have := r.length
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (lt_irrefl i ((z i (by omega)).mpr lt)).elim
  · exact eq
  exact (lt_irrefl j ((z j (by omega)).mp gt)).elim

theorem mimic (s : Sorted f n a) (l : Prefix (load a) n x i) :
    Same f n (prior (load a) i) x := by
  intro k hk
  obtain ⟨j,hj,eq⟩ := s.covers k hk
  have valid := l.length
  have cut := l.iff j hj
  rw [← eq,prior]
  split
  next zero => omega
  next nz =>
    have parent := (l.iff (i-1) (by omega)).mp (by omega)
    by_cases a : j < i
    · have le := s.order (show j ≤ i-1 by omega) (by omega)
      omega
    omega

abbrev Book := Array ℕ × ℕ × ℕ
abbrev Call := Book × Radix.Key

def value (z : Call × ℕ) := load z.1.1.1 z.2
def valueCode : Formula Bit value := by fixed_formula

def seek (r : Radix.Key → ℕ) (z : Call) :=
  binary valueCode (z,r z.2,z.1.2.1,z.1.2.2)

theorem checkedSeek {r : Radix.Key → ℕ} (q : View Bit r) :
    Checked Bit (fun z => keep z (seek r z)) := by
  have v : View Bit (fun z : Call => (r z.2,z.1.2.1,z.1.2.2)) :=
    .pair (.comp (.snd .arg) q) (by certify_cost)
  exact .output (.input (.save (.pair .index (.pair .index .index)) v)
    (checkedBinary valueCode)) (.split .fst .arg)

def locate := Fixed.both (seek Prod.fst) (Fixed.both (seek (fun z => z.2.1))
  (Fixed.both (seek (fun z => z.2.2.1)) (seek (fun z => z.2.2.2))))

theorem checkedLocate : Checked Bit (fun z => keep z (locate z)) :=
  checkedBoth (checkedSeek (.fst .arg)) (checkedBoth (checkedSeek (.fst (.snd .arg)))
    (checkedBoth (checkedSeek (.fst (.snd (.snd .arg)))) (checkedSeek (.snd (.snd (.snd .arg))))))

def Located (a : Array ℕ) (n : ℕ) (r v : Radix.Key) :=
  Prefix (load a) n r.1 v.1 ∧ Prefix (load a) n r.2.1 v.2.1 ∧
  Prefix (load a) n r.2.2.1 v.2.2.1 ∧ Prefix (load a) n r.2.2.2 v.2.2.2

theorem locate_spec : ∃ C : ℕ, ∀ {f n a h}, Sorted f n a → n < 2^h → ∀ r : Radix.Key,
    let z := locate ((a,n,h),r)
    Located a n r z.1 ∧ z.2 ≤ C*(h+1) := by
  obtain ⟨C,b⟩ := binary_spec valueCode
  refine ⟨4*C+16,?_⟩
  intro f n a h s hi r
  have one (v) : let t := seek v ((a,n,h),r)
      Prefix (load a) n (v r) t.1 ∧ t.2 ≤ 1+C*h :=
    b ((a,n,h),r) _ _ _ s.order hi
  obtain ⟨x,u⟩ := one Prod.fst
  obtain ⟨y,v⟩ := one (fun z => z.2.1)
  obtain ⟨w,g⟩ := one (fun z => z.2.2.1)
  obtain ⟨p,l⟩ := one (fun z => z.2.2.2)
  simp only [locate,Fixed.both,Cost.bind,ret]
  refine ⟨⟨x,y,w,p⟩,?_⟩
  rw [Nat.mul_succ,Nat.add_mul,Nat.mul_assoc]
  omega

end GMP.Near.Replay.Order
