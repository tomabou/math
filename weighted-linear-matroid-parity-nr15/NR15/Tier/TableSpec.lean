import NR15.Tier.TableCode

/-! The actual array emitted by Builder is the O1 matrix, with two
consecutive numerical columns per pair. -/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53 Ordinary Sum Matrix
variable {F B W Y : Type} [Field F] {b : ℕ} {x : Input F}
  {U : Set (Fin b)} {q : Prop} {leg : Y → Fin b ⊕ W}
  {K : Matrix (Fin b) W F} {f : Fin b ⊕ W → F} {loc : Y → ℕ}

def rowCode : Rows (Fin b) → ℕ
  | inl (inl i) => i.val
  | inl (inr i) => b + i.val
  | inr _ => 2*b

def colCode (x : Input F) (loc : Y → ℕ) : Sel U q Y → ℕ
  | inl (i,c) => 2*i.val.val + c.toNat
  | inr (inl (_,c)) => 2 * limit x + c.toNat
  | inr (inr y) => 2 * black x + loc y

theorem row_lt (r : Rows (Fin b)) : rowCode r < 2*b+1 := by
  rcases r with ((i|i)|u) <;> simp [rowCode] <;> omega

theorem row_inj : Function.Injective (rowCode (b := b)) := by
  rintro ((i|i)|u) ((j|j)|v) h <;>
    simp [rowCode, Fin.ext_iff] at h ⊢ <;> omega

structure Represents (x : Input F) (K : Matrix (Fin b) W F)
    (f : Fin b ⊕ W → F) (leg : Y → Fin b ⊕ W) (loc : Y → ℕ) : Prop where
  height : black x = b
  fits : ∀ y, loc y < 2 * count x
  unique : Function.Injective loc
  test : ∀ i : Fin b, blackTest x i.val = f (inl i)
  blackSlot : ∀ y i, leg y = inl i → slot x (loc y) = i.val
  whiteSlot : ∀ y j, leg y = inr j → b ≤ slot x (loc y)
  contactAt : ∀ y j, leg y = inr j → ∀ i : Fin b, contact x i.val (loc y) = K i j
  whiteAt : ∀ y j, leg y = inr j → whiteTest x (loc y) = f (inr j)

variable (p : Represents x K f leg loc)

include p in
omit [Field F] in
theorem col_lt (ok : q → white x = true) (k : Sel U q Y) :
    colCode x loc k < cols x := by
  have a := p.height
  rcases k with (⟨i,c⟩|⟨u,c⟩|y)
  · cases c <;> simp only [colCode,cols,pairs,limit] <;> simp<;> omega
  · have w := ok u.property
    cases c <;> simp [colCode,cols,pairs,w] <;> omega
  · have d := p.fits y
    simp only [colCode,cols,pairs,limit]
    omega

include p in
omit [Field F] in
theorem col_inj : Function.Injective (colCode (U := U) (q := q) x loc) := by
  have a := p.height
  rintro (⟨i,c⟩|⟨u,c⟩|y) (⟨j,d⟩|⟨v,d⟩|z) h
  · cases c <;> cases d <;> simp [colCode,Subtype.ext_iff,Fin.ext_iff] at h ⊢ <;> omega
  · cases c <;> cases d <;> simp [colCode,limit] at h <;> omega
  · cases c <;> simp [colCode] at h <;> omega
  · cases c <;> cases d <;> simp [colCode,limit] at h <;> omega
  · have e : u = v := Subsingleton.elim _ _
    subst v
    cases c <;> cases d <;> simp [colCode] at h ⊢
  · have t := p.fits z
    cases c <;> simp [colCode,limit] at h <;> omega
  · cases d <;> simp [colCode] at h <;> omega
  · have t := p.fits y
    cases d <;> simp [colCode,limit] at h <;> omega
  · simp [colCode, p.unique.eq_iff] at h ⊢
    exact h

theorem unit_eq (r s : Rows (Fin b)) :
    unit (rowCode r) (rowCode s) = (Pi.single r 1 : Rows (Fin b) → F) s := by
  by_cases e : r = s
  · subst r; simp [unit]
  · simp [unit, row_inj.eq_iff, e]

include p in
theorem initial (i : U) (c : Bool) (r : Rows (Fin b)) :
    value x (rowCode r) (colCode (q := q) x loc (inl (i,c))) =
      data (table (white x) K f) (tag U q leg) r (inl (i,c)) := by
  have a : 2*i.val.val+c.toNat < 2*black x := by
    rw [p.height]
    cases c <;> simp; omega
  have div : (2*i.val.val+c.toNat)/2 = i.val.val := by cases c <;> simp; omega
  unfold value
  simp only [colCode, ite_eq_left a, div]
  rw [p.height]
  cases c
  · have h : (2*i.val.val+false.toNat)%2 = 0 := by simp
    rw [ite_eq_left h]
    exact unit_eq (F := F) r (eRow i.val)
  · have h : (2*i.val.val+true.toNat)%2 ≠ 0 := by simp
    rw [ite_eq_right h]
    exact unit_eq (F := F) r (dRow i.val)

include p in
theorem candidate (y : Y) (r : Rows (Fin b)) :
    value x (rowCode r) (colCode (U := U) (q := q) x loc (inr (inr y))) =
      data (table (white x) K f) (tag U q leg) r (inr (inr y)) := by
  have hi : 2*black x+loc y < 2*limit x := by
    have := p.fits y
    unfold limit; omega
  have h : ¬2*black x+loc y < 2*black x := by omega
  simp only [value,colCode,ite_eq_right h,ite_eq_left hi,Nat.add_sub_cancel_left,
    data, Matrix.of_apply, tag]
  cases e : leg y with
  | inl i =>
    rw [p.blackSlot _ _ e, p.height, ite_eq_left i.isLt]
    exact unit_eq (F := F) r (dRow i)
  | inr j =>
    rw [p.height, ite_eq_right (not_lt_of_ge (p.whiteSlot _ _ e))]
    rcases r with ((i|i)|u)
    · simp [rowCode, i.isLt, raw, table, p.contactAt _ _ e]
    · have n : b + i.val ≠ 2*b := by omega
      simp [rowCode, n, raw, table]
    · have n : ¬2*b < b := by omega
      simp [rowCode, n, raw, table, p.whiteAt _ _ e]


include p in
theorem last (ok : q → white x = true) (u : {_u : Unit // q}) (c : Bool)
    (r : Rows (Fin b)) :
    value x (rowCode r) (colCode (U := U) x loc (inr (inl (u,c)))) =
      data (table (white x) K f) (tag U q leg) r (inr (inl (u,c))) := by
  have w := ok u.property
  have a : ¬2*limit x+c.toNat < 2*black x := by unfold limit; omega
  have d : ¬2*limit x+c.toNat < 2*limit x := by omega
  rw [colCode]
  simp only [value,ite_eq_right a,ite_eq_right d]
  rw [p.height]
  cases c
  · have h : (2*limit x+false.toNat)%2 = 0 := by simp
    rw [ite_eq_left h]
    exact unit_eq (F := F) r (extra (Fin b))
  · have h : (2*limit x+true.toNat)%2 ≠ 0 := by simp
    rw [ite_eq_right h]
    rcases r with ((i|i)|u)
    · simp [rowCode, i.isLt, tag, data, table, p.test, w]
    · simp [rowCode, tag, data, table]
    · have n : ¬2*b < b := by omega
      simp [rowCode, n, tag, data, table]

include p in
theorem table_spec (ok : q → white x = true) (r : Rows (Fin b)) (k : Sel U q Y) :
    (build x).2.1.1 (rowCode r) (colCode x loc k) =
      data (table (white x) K f) (tag U q leg) r k := by
  have hi : rowCode r < rows x := by rw [rows,p.height]; exact row_lt r
  rw [build]
  simp only [rectangle_in _ hi (col_lt p ok k)]
  rcases k with (⟨i,c⟩|⟨u,c⟩|y)
  · exact initial p i c r
  · exact last p ok u c r
  · exact candidate p y r

theorem price_real (x : Input F) {j : ℕ} (h : j < count x) :
    (build x).2.1.2 (black x + j) = - scores x j := by
  have m : black x + j < limit x := Nat.add_lt_add_left h _
  have a : black x + j < pairs x := m.trans_le (Nat.le_add_right _ _)
  simp [build, tab_in _ _ a, price,m]

theorem seed_init (x : Input F) {j : ℕ} (h : j < black x) :
    (build x).2.2.1 j = true := by
  have a : j < pairs x := h.trans_le
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  simp [build, tab_in _ _ a, seed, h]

theorem seed_trial (x : Input F) (h : white x = true) :
    (build x).2.2.1 (limit x) = true := by
  have a : limit x < pairs x := by simp [pairs,h]
  simp [build, tab_in _ _ a, seed, h]

end NR15.Tier.Builder
