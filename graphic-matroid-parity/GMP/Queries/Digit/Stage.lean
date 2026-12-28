import GMP.Queries.Digit.Group
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# One complete digit stage

Lists are grouped by a single numeric address, consisting of the
source and one digit of the other endpoint. The algebra is independent
of the order of group members. The specification below uses the list
order, which is also preserved by deletion.
-/

namespace GMP.Queries.Digit

variable {R : Type} {F N j : ℕ} {p : ℕ → Bit} {r g : R → Bit}

def addr (F j : ℕ) (w : Walk R) :=
  (key F j w).1 * F + (key F j w).2

theorem Level.address {w : Walk R} (a : Level F j N w) (pos : 0 < F) :
    addr F j w < N*F := by
  have b := Nat.mod_lt (w.dst / F^j) pos
  have := Nat.mul_le_mul_right F a.left
  rw [Nat.succ_mul] at this
  unfold addr key
  dsimp
  omega

theorem addr_eq {w u : Walk R} (pos : 0 < F) (same : addr F j w = addr F j u) :
    key F j w = key F j u := by
  have b := Nat.mod_lt (w.dst / F^j) pos
  have c := Nat.mod_lt (u.dst / F^j) pos
  simp only [addr,key] at same ⊢
  have h : w.src = u.src := by
    rcases lt_trichotomy w.src u.src with e|e|e
    · have := Nat.mul_le_mul_right F e
      rw [Nat.succ_mul] at this
      omega
    · exact e
    · have := Nat.mul_le_mul_right F e
      rw [Nat.succ_mul] at this
      omega
  rw [h] at same
  exact Prod.ext h (Nat.add_left_cancel same)

/-- All positions with the given source and new digit. -/
def bucket (F j : ℕ) (xs : List (Walk R)) (k : ℕ) :=
  xs.filter (fun w => addr F j w == k)

def collect (F j N : ℕ) (xs : List (Walk R)) {A : Type} (h : List (Walk R) → List A) :=
  (List.range (N*F)).flatMap fun i => h (bucket F j xs i)

def marked (F j N : ℕ) (xs : List (Walk R)) := collect F j N xs first
def after (F j N : ℕ) (xs : List (Walk R)) := collect F j N xs adjacent

variable {xs : List (Walk R)} {x : Walk R}

theorem mem_bucket {k : ℕ} :
    x ∈ bucket F j xs k ↔ x ∈ xs ∧ addr F j x = k := by
  simp [bucket]

theorem mem_collect {A : Type} {h : List (Walk R) → List A} {i : A} :
    i ∈ collect F j N xs h ↔ ∃ k < N*F, i ∈ h (bucket F j xs k) := by
  simp [collect]

theorem carry {u : Walk R} (pos : 0 < F) (h : u ∈ after F j N xs) :
    ∃ a ∈ xs, ∃ b ∈ xs, u = join a b ∧ key F j a = key F j b := by
  obtain ⟨k,_,hk⟩ := mem_collect.mp h
  obtain ⟨a,ha,b,hb,rfl⟩ := adjacent_mem hk
  rw [mem_bucket] at ha hb
  exact ⟨a,ha.1,b,hb.1,rfl,addr_eq pos (ha.2.trans hb.2.symm)⟩

theorem level_after (pos : 0 < F) (lv : ∀ w ∈ xs, Level F j N w) :
    ∀ w ∈ after F j N xs, Level F (j+1) N w := by
  intro w h
  obtain ⟨a,ha,b,hb,rfl,eq⟩ := carry pos h
  exact (lv a ha).step (lv b hb) eq

theorem trace_after (pos : 0 < F) (tr : ∀ w ∈ xs, Trace p r g w) :
    ∀ w ∈ after F j N xs, Trace p r g w := by
  intro w h
  obtain ⟨a,ha,b,hb,rfl,eq⟩ := carry pos h
  exact (tr a ha).combine (tr b hb) (congrArg Prod.fst eq)

theorem lift_zero (pos : 0 < F) (lv : ∀ w ∈ xs, Level F j N w)
    (init : ∀ i ∈ marked F j N xs, r i = 0)
    (next : ∀ w ∈ after F j N xs, score r w = 0) : ∀ w ∈ xs, score r w = 0 := by
  intro w h
  have bound := (lv w h).address pos
  apply backwards r (bucket F j xs (addr F j w))
  · exact fun i hi => init i (mem_collect.mpr ⟨_,bound,hi⟩)
  · exact fun i hi => next i (mem_collect.mpr ⟨_,bound,hi⟩)
  · exact mem_bucket.mpr ⟨h,rfl⟩

theorem marks_size (lv : ∀ w ∈ xs, Level F j N w) :
    (marked F j N xs).length ≤ N*F*2^j := by
  unfold marked collect
  rw [List.length_flatMap]
  apply le_trans (List.sum_le_sum (g := fun _ => 2^j) (fun i _ =>
    head_bound (fun w hw => (lv w (mem_bucket.mp hw).1).short)))
  simp

theorem bucket_size (xs : List (Walk R)) (F j N : ℕ) :
    (∑ i ∈ Finset.range (N*F), (bucket F j xs i).length) ≤ xs.length := by
  induction xs with
  | nil => simp [bucket]
  | cons w xs ih =>
    have e (i : ℕ) : (bucket F j (w::xs) i).length =
        (bucket F j xs i).length + if addr F j w = i then 1 else 0 := by
      by_cases h : addr F j w = i <;> simp [bucket,h]
    simp only [e,Finset.sum_add_distrib,List.length_cons,Finset.sum_ite_eq]
    split <;> omega

theorem after_size (xs : List (Walk R)) (F j N : ℕ) :
    (after F j N xs).length ≤ xs.length := by
  unfold after collect
  have eq (k : ℕ) (f : ℕ → ℕ) : ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  rw [List.length_flatMap,eq]
  exact le_trans (Finset.sum_le_sum (fun i _ => by
    simp [adjacent_size])) (bucket_size xs F j N)

end GMP.Queries.Digit
