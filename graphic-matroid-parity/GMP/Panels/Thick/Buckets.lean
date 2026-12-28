import GMP.Panels.Thick.Stream

/-!
# Partitioning the selected pair identifiers

One representative opens the bucket for all selected pairs of its
child cut. The sum of the sizes read by the representatives is at
most the length of the input group.
-/

namespace GMP.Panels.Thick.Buckets

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}
variable {f : ℕ → ℕ} {t : Sparse}


def seats (f : ℕ → ℕ) (m k : ℕ) :=
  (List.range m).filter (fun i => f i = k)

@[simp] theorem mem_seats : i ∈ seats f m k ↔ i < m ∧ f i = k := by
  simp [seats]

theorem distinct (f : ℕ → ℕ) (m k : ℕ) : (seats f m k).Nodup :=
  List.nodup_range.filter _

theorem add_seat (f : ℕ → ℕ) (m k : ℕ) :
    seats f (m+1) k = if f m = k then seats f m k ++ [m] else seats f m k := by
  by_cases h : f m = k <;> simp [seats,List.range_succ,h]

theorem less (f : ℕ → ℕ) (m k : ℕ) : (seats f m k).length ≤ m := by
  simpa [seats] using (List.length_filter_le (fun i => decide (f i = k)) (List.range m))

def first (f : ℕ → ℕ) (m k : ℕ) := (seats f m k)[0]?.getD 0

theorem leader {k : ℕ} (p : i < m) (g : f i = k) :
    first f m k < m ∧ f (first f m k) = k := by
  have me := mem_seats.mpr ⟨p,g⟩
  apply mem_seats.mp
  unfold first
  cases l : seats f m k with
  | nil => rw [l] at me; contradiction
  | cons x xs => simp

theorem nonempty (p : i < m) (g : f i = k) : 0 < (seats f m k).length :=
  List.length_pos_of_mem (mem_seats.mpr ⟨p,g⟩)

def count (f : ℕ → ℕ) (m i : ℕ) :=
  if first f m (f i) = i then (seats f m (f i)).length else 0

theorem sum_length (f : ℕ → ℕ) (m k : ℕ) :
    (seats f m k).length = ∑ i ∈ range m, if f i = k then 1 else 0 := by
  rw [← List.toFinset_card_of_nodup (distinct _ _ _),← card_filter]
  congr 1
  ext i
  simp

theorem cost_bound (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range m, count f m i ≤ m := by
  have one (i) : count f m i = ∑ j ∈ range m,
      if f j = f i ∧ first f m (f j) = i then 1 else 0 := by
    rw [count,sum_length]
    split
    next yes =>
      apply sum_congr rfl
      intro j _
      by_cases e : f j = f i <;> simp [e,yes]
    next no =>
      symm
      refine sum_eq_zero fun j _ => ite_eq_right ?_
      rintro ⟨e,h⟩
      exact no (e ▸ h)
  simp_rw [one]
  rw [sum_comm]
  refine (Stream.sum_pointwise (m := 1) (n := m) (u := fun j =>
    ∑ i ∈ range m, if f j = f i ∧ first f m (f j) = i then 1 else 0) ?_).trans_eq (one_mul _)
  intro j _
  refine le_trans (b := ∑ i ∈ range m, if first f m (f j) = i then 1 else 0) ?_ ?_
  · exact sum_le_sum fun i _ => by split_ifs <;> simp_all
  rw [sum_ite_eq]
  split <;> omega

end GMP.Panels.Thick.Buckets

namespace GMP.Panels.Thick.Buckets

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}
variable {f : ℕ → ℕ} {t : Sparse}


def span (n m : ℕ) := n*(m+1)

def size (s : Sparse) (m k : ℕ) := s.value (Grid.mix k 0 (m+1))
def entry (s : Sparse) (m k i : ℕ) := s.value (Grid.mix k (i+1) (m+1))

def insert (m k p : ℕ) (s : Sparse) :=
  let a := size s m k
  let t := put s (Grid.mix k (a+1) (m+1)) p
  put t (Grid.mix k 0 (m+1)) (a+1)

def make (n m : ℕ) (f : ℕ → ℕ) :=
  Micro.sweep (fun i t => insert m (f i) i t) (blank (span n m)) m

structure Packed (n m : ℕ) (f : ℕ → ℕ) (p : ℕ) (s : Sparse) : Prop where
  fit : s.size = span n m
  lengths : ∀ k < n, size s m k = (seats f p k).length
  cell : ∀ k < n, ∀ i < (seats f p k).length, (seats f p k)[i]? = some (entry s m k i)

variable {p : ℕ}

theorem update_at (fit : t.size = span n m) (hi : i < n) (left : x ≤ m) (right : y ≤ m)
    (a : ℕ) : (put t (Grid.mix i x (m+1)) a).value (Grid.mix j y (m+1)) =
      if i = j ∧ x = y then a else t.value (Grid.mix j y (m+1)) := by
  have l := Nat.lt_succ_of_le left
  have r := Nat.lt_succ_of_le right
  rw [put,Sparse.value_setAt ((Grid.mix_lt hi l).trans_eq fit.symm)]
  simp only [Grid.mix_inj l r]

theorem Packed.write (ok : Packed n m f p t) (hp : p < m) (key : f p < n)
    (u : ℕ) (hu : u ≤ m) (j : ℕ) :
    (insert m (f p) p t).value (Grid.mix j u (m+1)) =
      if f p = j ∧ 0 = u then (seats f p (f p)).length+1
      else if f p = j ∧ (seats f p (f p)).length+1 = u then p
      else t.value (Grid.mix j u (m+1)) := by
  have len : (seats f p (f p)).length+1 ≤ m := (less _ _ _).trans_lt hp
  simp only [insert,ok.lengths _ key]
  rw [update_at (by rw [put_size,ok.fit]) key (Nat.zero_le _) hu,
    update_at ok.fit key len hu]

theorem Packed.next (ok : Packed n m f p t) (hp : p < m) (key : f p < n) :
    Packed n m f (p+1) (insert m (f p) p t) := by
  constructor
  · simp only [insert,put_size,ok.fit]
  · intro j hj
    rw [size,ok.write hp key 0 (Nat.zero_le _) _,add_seat]
    by_cases h : f p = j
    · simp [h]
    simp only [h,false_and,ite_false]
    exact ok.lengths j hj
  intro j hj i hi
  have b : i+1 ≤ m := hi.trans_le ((less _ _ _).trans hp)
  rw [entry,ok.write hp key _ b _,add_seat]
  rw [add_seat] at hi
  by_cases h : f p = j
  · simp only [h,ite_true,true_and,List.length_append,List.length_cons,List.length_nil] at hi ⊢
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · rw [List.getElem?_append_left l,ite_eq_right (by omega),ite_eq_right (by omega)]
      exact ok.cell j hj i l
    simp
  simp only [h,false_and,ite_false] at hi ⊢
  exact ok.cell j hj i hi

theorem complete (valid : ∀ i < m, f i < n) : Packed n m f m (make n m f) := by
  refine sweep_spec (g := fun i t => insert m (f i) i t) (s := blank (span n m)) (n := m)
    (Packed n m f) ⟨rfl,fun _ _ => rfl,?_⟩ (fun i hi _ st => st.next hi (valid i hi))
  simp [seats]

end GMP.Panels.Thick.Buckets

namespace GMP.Panels.Thick.Buckets

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}
variable {f : ℕ → ℕ} {t : Sparse}


def idAt (X : Array ℕ) (i : ℕ) := X[i]?.getD 0

def select (X : Array ℕ) (s : Sparse) (k : ℕ) :=
  Stream.tabulate (size s X.size k) (fun j => idAt X (entry s X.size k j))

theorem Packed.first_eq (ok : Packed n m f m t) (hi : i < m) (hk : f i < n) :
    entry t m (f i) 0 = first f m (f i) := by
  rw [first,ok.cell _ hk _ (nonempty hi rfl),Option.getD_some]

variable {X : Array ℕ}

theorem selected (ok : Packed n X.size f X.size t) (hk : k < n) :
    (select X t k).toList = (seats f X.size k).map (idAt X) := by
  unfold select
  rw [ok.lengths _ hk]
  apply List.ext_getElem?
  intro i
  rw [Array.getElem?_toList,List.getElem?_map]
  by_cases h : i < (seats f X.size k).length
  · rw [Stream.cell_tabulate _ h,ok.cell _ hk _ h]; rfl
  rw [List.getElem?_eq_none_iff.mpr (le_of_not_gt h),
    Array.getElem?_eq_none (by rw [Stream.size_tabulate]; exact le_of_not_gt h)]
  rfl

open Decoder
variable {M : ℕ} {Q R : UMP.Selection M} {D : Schedule X.size Q}

theorem id_eq (read : Encodes X (Fin.val ∘ D.id)) (i : Fin X.size) :
    idAt X i.val = (D.id i).val := by rw [idAt,read.2]; rfl

theorem recorded (read : Encodes X (Fin.val ∘ D.id))
    (ok : Packed n X.size f X.size t) (hk : k < n)
    (contain : ∀ p ∈ R, p ∈ Q)
    (mem : ∀ i : Fin X.size, f i.val = k ↔ D.id i ∈ R) :
    Recorded R (select X t k) := by
  rw [Decoder.Recorded,selected ok hk]
  constructor
  · refine List.Nodup.map_on ?_ (distinct _ _ _)
    intro i hi j hj eq
    have il := (mem_seats.mp hi).1
    have jl := (mem_seats.mp hj).1
    have ne : (D.id ⟨i,il⟩).val = (D.id ⟨j,jl⟩).val :=
      (id_eq read ⟨i,il⟩).symm.trans (eq.trans (id_eq read ⟨j,jl⟩))
    exact congrArg Fin.val (D.inj (Fin.ext ne))
  intro b
  rw [List.mem_map]
  constructor
  · rintro ⟨i,p,rfl⟩
    obtain ⟨l,r⟩ := mem_seats.mp p
    exact ⟨_,(mem ⟨i,l⟩).mp r,(id_eq read _).symm⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨i,rfl⟩ := (D.all _).mp (contain p hp)
  exact ⟨i.val,mem_seats.mpr ⟨i.isLt,(mem i).mpr hp⟩,id_eq read i⟩

end GMP.Panels.Thick.Buckets

namespace GMP.Panels.Thick.Buckets

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}
variable {f : ℕ → ℕ} {t : Sparse}


variable {w n m k p : X → ℕ} {key : X → ℕ → ℕ} {a : X → Sparse} {A : X → Array ℕ}

def headCode (len : Code w m) (lane : Code w k) (data : View Bit a) :
    Code w (fun x => size (a x) (m x) (k x)) :=
  ((len.both lane).map (g := fun z : ℕ × ℕ => Grid.mix z.2 0 (z.1+1))
    (by unfold Grid.mix; fixed_formula)).atField data

def itemCode (len : Code w m) (lane : Code w k) (index : Code w p) (data : View Bit a) :
    Code w (fun x => entry (a x) (m x) (k x) (p x)) :=
  ((len.both (lane.both index)).map (g := fun z : ℕ × ℕ × ℕ => Grid.mix z.2.1 (z.2.2+1) (z.1+1))
    (by unfold Grid.mix; fixed_formula)).atField data

def insertCode (len : Code w m) (lane : Code w k) (index : Code w p) :
    Edit w (fun z => insert (m z.1) (k z.1) (p z.1) z.2) := by
  let pos := headCode (len.left Sparse) (lane.left Sparse) (a := Prod.snd) (.snd .arg)
  let shape := (len.left Sparse).both (lane.left Sparse)
  let append := (shape.both pos).map (g := fun z => Grid.mix z.1.2 (z.2+1) (z.1.1+1))
    (by unfold Grid.mix; fixed_formula)
  let ctr := shape.map (g := fun z : ℕ × ℕ => Grid.mix z.2 0 (z.1+1))
    (by unfold Grid.mix; fixed_formula)
  let now := Edit.write (w := w) (append.both (index.left Sparse))
  let next := Edit.write (w := w) (ctr.both (pos.add (.number _ 1)))
  refine (now.pipe next).cast ?_
  intro z
  have ne : Grid.mix (k z.1) (size z.2 (m z.1) (k z.1)+1) (m z.1+1) ≠
      Grid.mix (k z.1) 0 (m z.1+1) := by unfold Grid.mix; omega
  have eq : size (put z.2 (Grid.mix (k z.1) (size z.2 (m z.1) (k z.1)+1) (m z.1+1))
      (p z.1)) (m z.1) (k z.1) = size z.2 (m z.1) (k z.1) :=
    Geo.outside ne (p z.1)
  simp only [eq,insert]

def makeCode (cap : Code w n) (len : Code w m)
    (lane : Code (fun z : X × ℕ => w z.1) (fun z => key z.1 z.2)) :
    Linear w m (fun x => make (n x) (m x) (key x)) := by
  let room := (cap.both len).map (g := fun z => span z.1 z.2)
    (by unfold span; fixed_formula)
  let step := insertCode (len.left ℕ) lane (p := Prod.snd) (.fixed _ (by fixed_formula))
  exact Linear.build (Linear.reserve room) len step

def chooseCode (arr : View Bit A) (data : View Bit a) (lane : Code w k) :
    Linear w (fun z => size (a z) (A z).size (k z))
      (fun z => select (A z) (a z) (k z)) := by
  let len := Code.fixed w (Formula.length arr)
  let len' := headCode len lane data
  let p := itemCode (len.left ℕ) (lane.left ℕ) (p := Prod.snd) (.fixed _ (by fixed_formula))
    (.comp (.fst .arg) data)
  let f : Formula Bit (fun z : Array ℕ × ℕ => idAt z.1 z.2) := by unfold idAt; fixed_formula
  let val := p.after (Formula.focus (h := fun z : (X × ℕ) × ℕ => (A z.1.1,z.2))
    (.pair (.comp (.fst (.fst .arg)) arr) (.snd .arg)) f)
  exact Stream.enumerate .index 0 len' val

end GMP.Panels.Thick.Buckets
