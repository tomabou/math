import GMP.Shell.Groups

/-!
# Placement of direct, source, unit and zero records

There is one physical record slot per search name. Additional space
for zero copies is partitioned by the number of input pairs in each
outermost shell. This determines unique, disjoint positions even at
heights with no scanned unit. The global name of the zero copy is
shared by all copies of that step.
-/

namespace GMP.Shell.Layout

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Table := Array Position

def atName (a : Table) (x : ℕ) := Position.readAt a x

def owner (a : Table) (x : ℕ) := (atName a x).shell

def digit (a : Table) (p : ℕ) :=
  Cost.bind (Cost.mul 2 p) fun i =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.bind (Cost.read a j Position.blank) fun r =>
  ret r.shell

theorem digit_eq (a : Table) (p : ℕ) : digit a p = (owner a (2*p+1),6) := rfl

def labels (a : Table) (m H : ℕ) := Buckets.bucket (digit a) (List.range m) H

def base (a : Table) (m H : ℕ) := Buckets.offset (digit a) (List.range m) H

def height (a : Table) (ℓ H : ℕ) := ℓ - (atName a H).level

def step (a : Table) (ℓ x : ℕ) :=
  (atName a x).level - height a ℓ (owner a x)

def depth (a : Table) (ℓ H : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if owner a i = H ∧ (atName a i).scanned = true
      then max (depth a ℓ H i) (step a ℓ i)
      else depth a ℓ H i

def odd (p : Position) : Prop := (p.level % 2 = 0) ↔ p.side = true

instance (p : Position) : Decidable (odd p) := by unfold odd; infer_instance

def first (a : Table) (m H j : ℕ) := a.size + (base a m H + (j-1))

def ordered (kind x u y v H j g : ℕ) : Meta :=
  if v ≤ u then (kind,v,x,y,H,j,g,true) else (kind,u,y,x,H,j,g,false)

def shellRecord (a : Table) (m ℓ H j x kind : ℕ) : Meta :=
  let f := height a ℓ H + j
  let entrance := if j = 1 then H else 0
  ordered kind entrance (ℓ+1-f) x f H j (Meta.firstId (first a m H j))

def direct (a : Table) (r : ℕ) :=
  ordered 1 r (atName a r).level (r+1) (atName a (r+1)).level 0 0 0

def source (r : ℕ) : Meta := (2,0,r,r,0,0,0,false)

def main (a : Table) (m ℓ r : ℕ) : Meta :=
  let p := atName a r
  let H := owner a r
  let j := step a ℓ r
  if r = 0 then Meta.blank
  else if p.source then source r
  else if H = 0 then
    if r ≤ 2*m ∧ r%2 = 1 ∧ odd p then direct a r else Meta.blank
  else if p.scanned = true ∧ j ≠ 0 ∧ odd (atName a H)
    then shellRecord a m ℓ H j r 3 else Meta.blank

def extra (a : Table) (m ℓ H j : ℕ) : Meta :=
  if H ≠ 0 ∧ j ≤ depth a ℓ H a.size ∧ odd (atName a H)
    then shellRecord a m ℓ H j 0 4 else Meta.blank

/-- Size facts used by the physical constructor. The bound on each
scanned height is the input-pair count in its own maximal shell. -/
structure Fits (a : Table) (m ℓ : ℕ) : Prop where
  slots : 2*m < a.size
  names : ∀ x < a.size, owner a x < a.size
  count : ∀ x < a.size, (atName a x).scanned = true → owner a x ≠ 0 →
    step a ℓ x ≤ (labels a m (owner a x)).length

structure Built (a : Table) (m ℓ : ℕ) (b : Array Meta) : Prop where
  size : b.size = a.size+m
  primary : ∀ r < a.size, Meta.readAt b r = main a m ℓ r
  zero : ∀ H < a.size, ∀ j, 0 < j → j ≤ (labels a m H).length →
    Meta.readAt b (first a m H j) = extra a m ℓ H j
  cover : ∀ r, a.size ≤ r → r < b.size →
    ∃ H < a.size, ∃ j, 0 < j ∧ j ≤ (labels a m H).length ∧ r = first a m H j

variable {a : Table} {m ℓ x y H K i j : ℕ}

theorem mem_labels (a : Table) (m H p : ℕ) :
    p ∈ labels a m H ↔ p < m ∧ owner a (2*p+1) = H := by
  simp [labels,Buckets.bucket,digit_eq]

theorem digit_bound (h : Fits a m ℓ) (p : ℕ) (hp : p < m) :
    (digit a p).1 < a.size := h.names (2*p+1) (by have := h.slots; omega)

theorem first_lt (hj : 0 < j) (lim : j ≤ (labels a m H).length) :
    first a m H j < a.size+m := by
  have h := Buckets.slot_lt (digit a) (List.range m) (i := H) (k := j-1)
    (show j-1 < (labels a m H).length by omega)
  rw [List.length_range] at h
  exact Nat.add_lt_add_left h _

theorem first_inj (hi : 0 < i) (hi' : i ≤ (labels a m H).length)
    (hj : 0 < j) (hj' : j ≤ (labels a m K).length)
    (eq : first a m H i = first a m K j) : H = K ∧ i = j := by
  have same : H = K := by
    by_contra ne
    exact Buckets.slot_ne (digit a) (List.range m) (p := i-1) (q := j-1) ne
      (show i-1 < (labels a m H).length by omega) (show j-1 < (labels a m K).length by omega)
      (Nat.add_left_cancel eq)
  subst K
  unfold first at eq
  exact ⟨rfl,by omega⟩

theorem depth_mono (a : Table) (ℓ H : ℕ) : Monotone (depth a ℓ H) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [depth]
  split
  · exact le_max_left _ _
  exact le_rfl

theorem step_le_depth (hx : x < a.size) (scan : (atName a x).scanned = true) :
    step a ℓ x ≤ depth a ℓ (owner a x) a.size := by
  apply le_trans _ (depth_mono a ℓ (owner a x) hx)
  rw [depth,ite_eq_left ⟨rfl,scan⟩]
  exact le_max_right _ _

theorem Fits.depth_bound (h : Fits a m ℓ) (ne : H ≠ 0) (lim : i ≤ a.size) :
    depth a ℓ H i ≤ (labels a m H).length := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [depth]
    split
    · next hit =>
      obtain ⟨eq,scan⟩ := hit
      subst H
      exact max_le (ih (by omega)) (h.count _ lim scan ne)
    exact ih (by omega)

end GMP.Shell.Layout
