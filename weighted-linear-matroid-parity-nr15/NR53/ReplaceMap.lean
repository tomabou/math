import NR53.Dense

/-! P.15. A product of updates stores one address per factor. Addresses may repeat. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Replace
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i b d : ℕ}

section

abbrev Change (F : Type) := ℕ × Mem F
abbrev Report (F : Type) := Mem (Change F) × Grid F × Grid F
abbrev Rule (F : Type) := ℕ → Mem F → Change F
abbrev Endo (F : Type) [Field F] := Mem F →ₗ[F] Mem F

def chip (r : Change F) : Endo F :=
  LinearMap.id + (LinearMap.proj r.1).smulRight r.2

def transform (n : ℕ) (u : Report F) : Endo F :=
  LinearMap.id + ∑ j : Fin n, (LinearMap.proj (u.1 j.val).1).smulRight (u.2.1 j.val)

theorem transform_eq (n : ℕ) (u : Report F) (x : Mem F) :
    transform n u x = x + ∑ j : Fin n, x (u.1 j.val).1 • u.2.1 j.val := by
  simp [transform,LinearMap.sum_apply]

def Pad (t : ℕ) (x : Mem F) := ∀ j, t ≤ j → x j = 0

def Good (n t : ℕ) (u : Report F) :=
  ∀ i, i < n → Pad t (u.2.1 i) ∧ Pad t (u.2.2 i)

variable {u v : Report F} {Z : Grid F}

theorem pad_map (g : Good n t u) {x : Mem F} (h : Pad t x) :
    Pad t (transform n u x) := by
  intro j hj
  rw [transform_eq,Pi.add_apply,Finset.sum_apply,h j hj]
  simp [Pi.smul_apply,fun i : Fin n => (g i.val i.isLt).1 j hj]

def restrict (n : ℕ) (Z : Grid F) (u : Report F) :=
  rectangle n n (fun i j => Z i (u.1 j).1)

def applyMany (n t : ℕ) (Z : Grid F) (u : Report F) :=
  let Y := wide ((n,n),restrict n Z u,u.2.1) t
  rectangle n t (fun i j => Z i j + Y i j)

theorem apply_row (hi : i<n) (h : Pad t (Z i)) (g : Good n t u) :
    applyMany n t Z u i = transform n u (Z i) := by
  funext j
  by_cases hj : j<t
  · simp only [applyMany,wide,rectangle_in _ hi hj,dot,restrict,transform_eq,
      Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact congrArg (_+·) (sum_congr rfl fun k _ => by rw [rectangle_in _ hi k.isLt])
  · rw [pad_map g h j (by omega)]
    simp [applyMany,rectangle,hi,tab,hj]

def append (z : X) (n : ℕ) (a b : Mem X) : Mem X :=
  tab z (n+n) fun j => if j<n then a j else b (j-n)

@[simp] theorem append_l (z : X) (a b : Mem X) (h : i<n) :
    append z n a b i = a i := by simp [append,tab,h,show i<n+n by omega]

@[simp] theorem append_r (z : X) (a b : Mem X) (h : i<n) :
    append z n a b (n+i) = b i := by simp [append,tab,h]

def lower (n : ℕ) (Z : Grid F) := tab (fun _ => 0) n (fun i => Z (n+i))

@[simp] theorem lower_eq (h : i<n) : lower n Z i = Z (n+i) := tab_in _ _ h

end

/-! The two orientations of a column replacement. For forward substitution the second half acts on the stored displacements of the first half. -/
section

def merge (old : Bool) (n t : ℕ) (u v : Report F) : Report F :=
  (append (0,fun _ => 0) n u.1 v.1,
    append (fun _ => 0) n (if old then u.2.1 else applyMany n t u.2.1 v)
      (if old then applyMany n t v.2.1 u else v.2.1),
    append (fun _ => 0) n u.2.2 (if old then applyMany n t v.2.2 u else v.2.2))

variable {u v : Report F}

theorem good_merge (old : Bool) (g : Good n t u) (h : Good n t v) :
    Good (n+n) t (merge old n t u v) := by
  intro i hi
  by_cases r : i<n
  · cases old <;> simp only [merge,append_l _ _ _ r,Bool.false_eq_true,↓reduceIte]
    · rw [apply_row r (g i r).1 h]
      exact ⟨pad_map h (g i r).1,(g i r).2⟩
    · exact g i r
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt r)
    have l : k<n := by omega
    cases old <;> simp only [merge,append_r _ _ _ l,Bool.false_eq_true,↓reduceIte]
    · exact h k l
    · rw [apply_row l (h k l).1 g,apply_row l (h k l).2 g]
      exact ⟨pad_map g (h k l).1,pad_map g (h k l).2⟩

theorem composition (old : Bool) (g : Good n t u) (h : Good n t v) :
    transform (n+n) (merge old n t u v) =
      if old then (transform n u).comp (transform n v)
      else (transform n v).comp (transform n u) := by
  apply LinearMap.ext
  intro x
  rw [transform_eq,Fin.sum_univ_add]
  cases old
  · simp only [merge,Fin.val_castAdd,Fin.val_natAdd,append_l _ _ _ (Fin.isLt _),
      append_r _ _ _ (Fin.isLt _),Bool.false_eq_true,↓reduceIte,LinearMap.comp_apply,
      fun i : Fin n => apply_row i.isLt (g i.val i.isLt).1 h]
    rw [transform_eq n u,map_add,map_sum]
    simp only [map_smul]
    rw [transform_eq n v x]
    abel
  · simp only [merge,Fin.val_castAdd,Fin.val_natAdd,append_l _ _ _ (Fin.isLt _),
      append_r _ _ _ (Fin.isLt _),↓reduceIte,LinearMap.comp_apply,
      fun i : Fin n => apply_row i.isLt (h i.val i.isLt).1 g]
    rw [transform_eq n v,map_add,map_sum]
    simp only [map_smul]
    rw [transform_eq n u x]
    abel

end

/-! A sequential reference semantics and the compressed divide program for both kinds of replacement. -/
section

def advance (old : Bool) (A B : Endo F) :=
  if old then A.comp B else B.comp A

def adjust (old : Bool) (A : Endo F) (x : Mem F) := if old then x else A x

def output (old : Bool) (A : Endo F) (x : Mem F) := if old then A x else x

def seq (old : Bool) (f : Rule F) (V : Grid F) : ℕ → Endo F
  | 0 => LinearMap.id
  | i+1 =>
    let A := seq old f V i
    advance old A (chip (f i (adjust old A (V i))))

def action (old : Bool) (f : Rule F) (V : Grid F) (i : ℕ) :=
  f i (adjust old (seq old f V i) (V i))

def single (f : Rule F) (b : ℕ) (z : Mem F) : Report F :=
  (fun _ => f b z,fun _ => (f b z).2,fun _ => z)

def shift (old : Bool) (n t : ℕ) (Z : Grid F) (u : Report F) : Grid F :=
  if old then lower n Z else applyMany n t (lower n Z) u

def run (old : Bool) (f : Rule F) (t : ℕ) : ℕ → ℕ → Grid F → Report F
  | 0,b,Z => single f b (Z 0)
  | d+1,b,Z =>
    let n := 2^d
    let u := run old f t d b Z
    merge old n t u (run old f t d (b+n) (shift old n t Z u))

variable {old : Bool} {f : Rule F} {V Z : Grid F} {u v : Report F}

structure Start (old : Bool) (f : Rule F) (V Z : Grid F) (n t b : ℕ) : Prop where
  pad : ∀ j, j<n → Pad t (Z j)
  eq : ∀ j, j<n → Z j = adjust old (seq old f V b) (V (b+j))

structure Finish (old : Bool) (f : Rule F) (V : Grid F) (n t b : ℕ) (u : Report F) : Prop where
  good : Good n t u
  eq : seq old f V (b+n) = advance old (seq old f V b) (transform n u)
  records : ∀ j, j<n → u.1 j = action old f V (b+j)
  values : ∀ j, j<n →
    output old (seq old f V b) (u.2.2 j) = seq old f V (b+j) (V (b+j))

theorem start_right (h : Start old f V Z (n+n) t b) (l : Finish old f V n t b u) :
    Start old f V (shift old n t Z u) n t (b+n) := by
  have p (i : ℕ) (hi : i<n) : Pad t (lower n Z i) := by
    rw [lower_eq hi]
    exact h.pad _ (Nat.add_lt_add_left hi _)
  constructor
  · intro i hi
    cases old
    · exact (show Pad t (applyMany n t (lower n Z) u i) by
        rw [apply_row hi (p i hi) l.good]
        exact pad_map l.good (p i hi))
    · exact p i hi
  · intro i hi
    rw [l.eq,add_assoc]
    cases old
    · change applyMany _ _ _ _ i = _
      rw [apply_row hi (p i hi) l.good,lower_eq hi,h.eq _ (Nat.add_lt_add_left hi _)]
      rfl
    · exact (lower_eq hi).trans (h.eq _ (Nat.add_lt_add_left hi _))

theorem combine (l : Finish old f V n t b u) (r : Finish old f V n t (b+n) v) :
    Finish old f V (n+n) t b (merge old n t u v) := by
  refine ⟨good_merge old l.good r.good,?_,?_,?_⟩
  · rw [← add_assoc,r.eq,l.eq,composition old l.good r.good]
    cases old <;> rfl
  · intro j hj
    by_cases e : j<n
    · simpa only [merge,append_l _ _ _ e] using l.records _ e
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
      have w : k<n := by omega
      simpa only [merge,append_r _ _ _ w,add_assoc] using r.records _ w
  · intro j hj
    by_cases e : j<n
    · simpa only [merge,append_l _ _ _ e] using l.values _ e
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
      have w : k<n := by omega
      simp only [merge,append_r _ _ _ w,← add_assoc]
      have m := r.values _ w
      rw [l.eq] at m
      cases old
      · exact m
      · simp only [↓reduceIte,apply_row w (r.good k w).2 l.good]
        exact m

end

end NR53.Replace
