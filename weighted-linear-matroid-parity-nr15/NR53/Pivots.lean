import NR53.Product

/-!
P.2. A variant of the row elimination retaining the position of each
row, with the number w of eligible columns as the inactive sentinel.
Extra columns up to t receive the same row operations as the input.
-/
set_option autoImplicit false
namespace NR53.Elim
open Finset

section
variable {F : Type} [Field F] [DecidableEq F]

abbrev Table (F : Type) := Mem ℕ × Grid F

def find (w : ℕ) (a : Mem F) : ℕ :=
  scan w (fun j k => if a j = 0 then k else j) w

def oneRow (w t : ℕ) (X : Grid F) : Table F :=
  let k := find w (X 0)
  (fun _ => k,rectangle 1 t (fun _ j => if k < w then X 0 j / X 0 k else X 0 j))

def lower (n t : ℕ) (X : Grid F) :=
  rectangle n t (fun i j => X (n+i) j)

def coeff (n w : ℕ) (X : Grid F) (B : Table F) : Grid F :=
  rectangle n n (fun i j => if B.1 j < w then X i (B.1 j) else 0)

def reduce (n w t : ℕ) (X : Grid F) (B : Table F) : Grid F :=
  rectangle n t (fun i j => X i j - dot (coeff n w X B) B.2 n i j)

def stack (n t : ℕ) (A B : Table F) : Table F :=
  (tab 0 (n+n) (fun i => if i < n then A.1 i else B.1 (i-n)),
   rectangle (n+n) t (fun i j => if i < n then A.2 i j else B.2 (i-n) j))

def unite (n w t : ℕ) (A B : Table F) : Table F :=
  stack n t (A.1,reduce n w t A.2 B) B

def solve (w t : ℕ) : ℕ → Grid F → Table F
  | 0, X => oneRow w t X
  | d+1, X =>
    let n := 2^d
    let A := solve w t d X
    let B := solve w t d (reduce n w t (lower n t X) A)
    unite n w t A B

/-- An arbitrary finite linear relation, with repetitions allowed. -/
def Relation {J : Type} [Fintype J] (n : ℕ) (X : Grid F) (j : J → ℕ) (c : J → F) :=
  ∀ i < n, ∑ k, X i (j k) * c k = 0

def Same (n t : ℕ) (X Y : Grid F) :=
  ∀ {J : Type} [Fintype J] (j : J → ℕ), (∀ k, j k < t) → ∀ c : J → F,
    Relation n X j c ↔ Relation n Y j c

structure Reduced (n w : ℕ) (A : Table F) : Prop where
  limit : ∀ i < n, A.1 i ≤ w
  pivot : ∀ k < n, A.1 k < w → ∀ i < n, A.2 i (A.1 k) = if i = k then 1 else 0
  inactive : ∀ i < n, A.1 i = w → ∀ j < w, A.2 i j = 0

variable {n w t : ℕ} {X Y : Grid F} {A B : Table F}

omit [DecidableEq F] in
theorem Same.zero (h : Same n t X Y) {j : ℕ} (hj : j < t) (hx : ∀ i < n, X i j = 0) :
    ∀ i < n, Y i j = 0 := by
  have e := h (fun _ : Unit => j) (fun _ => hj) (fun _ => 1)
  simpa [Relation] using (e.mp (by simpa [Relation] using hx))

theorem find_spec (w : ℕ) (a : Mem F) :
    find w a = w ∧ (∀ j < w, a j = 0) ∨
      find w a < w ∧ a (find w a) ≠ 0 := by
  let s := scan w (fun j k => if a j = 0 then k else j)
  have aux (l : ℕ) :
      s l = w ∧ (∀ j < l, a j = 0) ∨ s l < l ∧ a (s l) ≠ 0 := by
    induction l with
    | zero => simp [s,scan]
    | succ l ih =>
      change (if a l = 0 then s l else l) = w ∧ _ ∨
        (if a l = 0 then s l else l) < l+1 ∧ a (if a l = 0 then s l else l) ≠ 0
      by_cases e : a l = 0
      · simp only [e,ite_true]
        rcases ih with h | h
        · refine Or.inl ⟨h.1,fun j hj => ?_⟩
          by_cases j = l
          · exact (congrArg a ‹j = l›).trans e
          · exact h.2 j (by omega)
        · exact Or.inr ⟨by omega,h.2⟩
      · simp [e]
  exact aux w

theorem oneRow_spec (w t : ℕ) (hw : w ≤ t) (X : Grid F) :
    Same 1 t X (oneRow w t X).2 ∧ Reduced 1 w (oneRow w t X) := by
  rcases find_spec w (X 0) with ⟨e,h⟩ | ⟨e,h⟩
  · constructor
    · intro J _ j hj c
      simp [Relation,oneRow,e,rectangle_in _ (by decide : 0 < 1) (hj _)]
    · constructor
      · simp [oneRow,e]
      · simp [oneRow,e]
      · intro i hi _ j hj
        simp [oneRow,e,hi,lt_of_lt_of_le hj hw,h j hj]
  · constructor
    · intro J _ j hj c
      simp only [Relation,Nat.lt_one_iff,forall_eq,oneRow,e,ite_true,
        rectangle_in _ (by decide : 0 < 1) (hj _)]
      simp only [div_eq_mul_inv,mul_right_comm (X 0 _) (X 0 (find w (X 0)))⁻¹,
        ← Finset.sum_mul,mul_eq_zero,inv_eq_zero,h,or_false]
    · constructor
      · exact fun _ _ => e.le
      · intro k hk _ i hi
        have hk' : k = 0 := by omega
        have hi' : i = 0 := by omega
        simp [oneRow,e,lt_of_lt_of_le e hw,hi',hk',div_self h]
      · intro i _ he
        exact False.elim (e.ne he)

end

/-! Conservation of every column relation under the two half eliminations. -/
section
variable {F J : Type} [Field F] [Fintype J]
  {n w t : ℕ} {X : Grid F} {A B : Table F} {j : J → ℕ} {c : J → F}

theorem reduce_relation (w : ℕ) (X : Grid F) (hj : ∀ k, j k < t)
    (rel : Relation n B.2 j c) :
    Relation n (reduce n w t X B) j c ↔ Relation n X j c := by
  have eq (i : ℕ) (hi : i < n) :
      ∑ k, reduce n w t X B i (j k) * c k = ∑ k, X i (j k) * c k := by
    simp only [reduce,rectangle_in _ hi (hj _),sub_mul,Finset.sum_sub_distrib,dot,
      Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,rel _ (Fin.isLt _),mul_zero,Finset.sum_const_zero,sub_zero]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [eq i hi]

theorem split_relation (X : Grid F) (n : ℕ) (c : J → F) (hj : ∀ k, j k < t) :
    Relation (n+n) X j c ↔ Relation n X j c ∧ Relation n (lower n t X) j c := by
  constructor
  · intro h
    refine ⟨fun i hi => h i (by omega),fun i hi => ?_⟩
    simpa only [lower,rectangle_in _ hi (hj _)] using h (n+i) (by omega)
  · rintro ⟨a,b⟩ i hi
    by_cases h : i < n
    · exact a i h
    · have hl : i-n < n := by omega
      simpa only [lower,rectangle_in _ hl (hj _),Nat.add_sub_of_le (Nat.le_of_not_lt h)]
        using b (i-n) hl

theorem stack_top (A B : Table F) {i : ℕ} (hi : i < n) (t : ℕ) :
    (stack n t A B).1 i = A.1 i ∧
    ∀ j < t, (stack n t A B).2 i j = A.2 i j := by
  have h : i < n+n := by omega
  exact ⟨by simp [stack,hi,h],fun j hj => by simp [stack,hi,h,hj]⟩

theorem stack_bottom (A B : Table F) {i : ℕ} (hi : i < n) (t : ℕ) :
    (stack n t A B).1 (n+i) = B.1 i ∧
    ∀ j < t, (stack n t A B).2 (n+i) j = B.2 i j := by
  have h : n+i < n+n := by omega
  exact ⟨by simp [stack,h],fun j hj => by simp [stack,h,hj]⟩

theorem stack_relation (n : ℕ) (A B : Table F) (c : J → F) (hj : ∀ k, j k < t) :
    Relation (n+n) (stack n t A B).2 j c ↔ Relation n A.2 j c ∧ Relation n B.2 j c := by
  rw [split_relation _ n c hj]
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp only [(stack_top A B hi t).2 _ (hj _)]
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp only [lower,rectangle_in _ hi (hj _),(stack_bottom A B hi t).2 _ (hj _)]

theorem same_unite (h : Same n t X A.2)
    (g : Same n t (reduce n w t (lower n t X) A) B.2) :
    Same (n+n) t X (unite n w t A B).2 := by
  intro J _ j hj c
  rw [split_relation _ n c hj,unite,stack_relation _ _ _ _ hj,h j hj c]
  constructor
  · rintro ⟨a,b⟩
    have d := (g j hj c).mp ((reduce_relation w _ hj a).mpr b)
    exact ⟨(reduce_relation w _ hj d).mpr a,d⟩
  · rintro ⟨u,d⟩
    have a := (reduce_relation w _ hj d).mp u
    exact ⟨a,(reduce_relation w _ hj a).mp ((g j hj c).mpr d)⟩

end

/-! Pivot isolation and the full induction for P.2. -/
section
variable {F : Type} [Field F] {n w t : ℕ} {A B : Table F}

theorem reduce_kills (X : Grid F) (hw : w ≤ t) (h : Reduced n w B)
    {k : ℕ} (hk : k < n) (ha : B.1 k < w) :
    ∀ i < n, reduce n w t X B i (B.1 k) = 0 := by
  intro i hi
  rw [reduce,rectangle_in _ hi (ha.trans_le hw),sub_eq_zero,dot,
    sum_eq_single_of_mem (⟨k,hk⟩ : Fin n) (mem_univ _)]
  · simp [h.pivot k hk ha k hk,coeff,hi,hk,ha]
  · intro j _ hj
    have ne : j.val ≠ k := fun e => hj (Fin.ext e)
    simp [h.pivot k hk ha j.val j.isLt,ne]

theorem reduce_keep (X : Grid F) (w : ℕ) {j : ℕ} (hj : j < t)
    (h : ∀ i < n, B.2 i j = 0) {i : ℕ} (hi : i < n) :
    reduce n w t X B i j = X i j := by
  rw [reduce,rectangle_in _ hi hj]
  simp [dot,h _ (Fin.isLt _)]

theorem reduce_null (X : Grid F) (B : Table F) (hw : w ≤ t)
    {i : ℕ} (hi : i < n) (h : ∀ j < w, X i j = 0) :
    ∀ j < w, reduce n w t X B i j = 0 := by
  intro j hj
  rw [reduce,rectangle_in _ hi (hj.trans_le hw),h j hj]
  have hc (k : Fin n) : coeff n w X B i k.val = 0 := by
    rw [coeff,rectangle_in _ hi k.isLt]
    split
    · exact h _ ‹_›
    · rfl
  simp [dot,hc]

theorem halves {P : ℕ → Prop} (a : ∀ i < n, P i) (b : ∀ i < n, P (n+i)) :
    ∀ i < n+n, P i := by
  intro i hi
  by_cases h : i < n
  · exact a i h
  · simpa only [Nat.add_sub_of_le (Nat.le_of_not_lt h)] using b (i-n) (by omega)

theorem reduced_unite (hw : w ≤ t) (a : Reduced n w A) (b : Reduced n w B)
    (dis : ∀ k < n, A.1 k < w → ∀ i < n, B.2 i (A.1 k) = 0) :
    Reduced (n+n) w (unite n w t A B) := by
  let D := (A.1,reduce n w t A.2 B)
  have top := fun i (hi : i < n) => stack_top D B hi t
  have bot := fun i (hi : i < n) => stack_bottom D B hi t
  change Reduced _ _ (stack n t D B)
  constructor
  · apply halves
    · intro i hi
      rw [(top i hi).1]
      exact a.limit i hi
    · intro i hi
      rw [(bot i hi).1]
      exact b.limit i hi
  · apply halves
    · intro k hk
      rw [(top k hk).1]
      intro ha
      have h : A.1 k < t := lt_of_lt_of_le ha hw
      apply halves
      · intro i hi
        rw [(top i hi).2 _ h]
        exact (reduce_keep A.2 w h (dis k hk ha) hi).trans (a.pivot k hk ha i hi)
      · intro i hi
        rw [(bot i hi).2 _ h,ite_eq_right (by omega : n+i ≠ k)]
        exact dis k hk ha i hi
    · intro k hk
      rw [(bot k hk).1]
      intro ha
      have h := ha.trans_le hw
      apply halves
      · intro i hi
        rw [(top i hi).2 _ h,ite_eq_right (by omega : i ≠ n+k)]
        exact reduce_kills A.2 hw b hk ha i hi
      · intro i hi
        rw [(bot i hi).2 _ h,b.pivot k hk ha i hi]
        simp
  · apply halves
    · intro i hi
      rw [(top i hi).1]
      intro h j hj
      rw [(top i hi).2 _ (hj.trans_le hw)]
      exact reduce_null A.2 B hw hi (a.inactive i hi h) j hj
    · intro i hi
      rw [(bot i hi).1]
      intro h j hj
      rw [(bot i hi).2 _ (hj.trans_le hw)]
      exact b.inactive i hi h j hj

theorem solve_spec [DecidableEq F] (d : ℕ) (hw : w ≤ t) (X : Grid F) :
    Same (2^d) t X (solve w t d X).2 ∧ Reduced (2^d) w (solve w t d X) := by
  induction d generalizing X with
  | zero => exact oneRow_spec w t hw X
  | succ d ih =>
    let n := 2^d
    let A := solve w t d X
    let R := reduce n w t (lower n t X) A
    obtain ⟨eq,a⟩ := ih X
    obtain ⟨er,b⟩ := ih R
    rw [pow_succ,Nat.mul_two,solve]
    refine ⟨same_unite eq er,reduced_unite hw a b ?_⟩
    exact fun k hk ha => er.zero (ha.trans_le hw)
      (reduce_kills _ hw a hk ha)

end

end NR53.Elim
