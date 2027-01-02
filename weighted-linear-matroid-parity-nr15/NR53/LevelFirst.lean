import NR53.LevelTrunk
import NR53.FlagScan

/-! The first depth at which a row becomes the smallest member of its cell. The sentinel handles rows that never own a cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}

section
variable (p : Sound n x)

section

include p

def sole (x : Cabinet F) (i d : ℕ) := !(flagged i (fun j => !(apart x i j d)))
def firstOf (x : Cabinet F) (i : ℕ) := Bisect.boundary (sole x i) (depth x i+1)

structure Owns (x : Cabinet F) (i : Fin n) (d : ℕ) : Prop where
  small : i.val < count x
  first : firstOf x i.val ≤ d
  wide : big x i.val d = true

omit p in
theorem row_iff : row x n i = true ↔ i.val < count x := by
  simp [row,side,small,count]

theorem sole_iff : sole x i.val d = true ↔
    ∀ j : Fin n, j.val < i.val → ¬common x i j d := by
  rw [sole,Bool.not_eq_true',Bool.eq_false_iff,Ne,NR53.flagged_iff]
  simp only [not_exists, not_and,Bool.not_eq_true']
  exact ⟨fun u j h r => u j.val h ((together p.own p.order).mpr r),
    fun t j h r => t ⟨j,h.trans i.isLt⟩ h ((together p.own p.order).mp r)⟩

theorem rise (v : sole x i.val d = true) (l : d ≤ e) : sole x i.val e = true :=
  (sole_iff p).mpr (fun j h r => (sole_iff p).mp v j h (earlier p.own p.order l r))

theorem first_spec (i : Fin n) :
    firstOf x i.val ≤ depth x i.val+1 ∧ sole x i.val (firstOf x i.val) = true ∧
    (0 < firstOf x i.val → sole x i.val (firstOf x i.val-1) = false) := by
  apply Bisect.spec
  exact (sole_iff p).mpr (by rintro j _ ⟨k,v,_⟩; exact Nat.not_succ_le_self _ v.1)

theorem first_iff : firstOf x i.val ≤ d ↔ sole x i.val d = true := by
  have u := first_spec p i
  refine ⟨rise p u.2.1,fun v => ?_⟩
  by_contra! l
  exact Bool.false_ne_true ((u.2.2 (Nat.zero_lt_of_lt l)).symm.trans
    (rise p v (Nat.le_sub_one_of_lt l)))

theorem owner_le (o : Owns x i d) (v : j ∈ (stamp x i d).1) : i ≤ j := by
  by_contra! h
  exact (sole_iff p).mp ((first_iff p).mp o.first) j h (in_rows.mp v).1

theorem owner_at (o : Owns x i d) : i ∈ (stamp x i d).1 :=
  in_rows.mpr ⟨⟨_,location p (big_depth p o.wide),location p (big_depth p o.wide)⟩,
    row_iff.mpr o.small⟩

theorem owner_eq (o : Owns x i d) (v : Owns x j e) (h : stamp x i d = stamp x j e) :
    i = j := le_antisymm (owner_le p o (by rw [h]; exact owner_at p v))
      (owner_le p v (by rw [← h];exact owner_at p o))

theorem cell_at (v : i ∈ cell x d k) :
    head x i d = k ∧ branch x i d = cell x d k := by
  have r := separate (location p v.1) v
  exact ⟨r,by rw [area p v.1,r]⟩

theorem owned (w : IndexStack.wide k (cell x d k)) :
    ∃ i : Fin n, Owns x i d ∧ i ∈ cell x d k := by
  have ⟨j,_,g,_⟩ := show IndexStack.wide k (cell x d k) from w
  have z := (layers p.own p.order d).tree k ⟨_,g⟩
  obtain ⟨b,r,l⟩ := Seen.row .self z w
  let s := rows (row x n) (cell x d k)
  have h : s.Nonempty := ⟨_,in_rows.mpr ⟨r,l⟩⟩
  let i := s.min' h
  obtain ⟨v,u⟩ := in_rows.mp (show i ∈ s from min'_mem s h)
  obtain ⟨a,c⟩ := cell_at p v
  refine ⟨i,⟨row_iff.mp u,(first_iff p).mpr ((sole_iff p).mpr ?_),
    (big_iff p).mpr ⟨v.1,by rw [a,c];exact w⟩⟩,v⟩
  intro j q t
  have m : j ∈ cell x d k := c ▸ (show j ∈ branch x i d from t)
  have rj := row_iff.mpr (q.trans (row_iff.mp u))
  exact (not_lt.mpr (min'_le s j (in_rows.mpr ⟨m,rj⟩))) q

end

/-! The change predicate scans individual row labels and counts members by one scalar loop. -/
section

include p

def dropped (x : Cabinet F) (i d e : ℕ) := flagged (count x)
  (fun j => !(apart x i j d) && apart x i j e)

def leave (x : Cabinet F) (i d e : ℕ) := !(decide (e < d)) &&
  (!big x i e || !(decide (label x i d = label x i e)) || dropped x i d e)

def exitAt (x : Cabinet F) (i d : ℕ) := Bisect.boundary (leave x i d) (depth x i+1)

theorem dropped_iff : dropped x i.val d e = false ↔
    (stamp x i d).1 ⊆ (stamp x i e).1 := by
  rw [dropped,Bool.eq_false_iff,Ne,NR53.flagged_iff]
  simp only [Bool.and_eq_true,Bool.not_eq_true']
  constructor
  · intro u j h
    obtain ⟨r,t⟩ := in_rows.mp h
    refine in_rows.mpr ⟨(together p.own p.order).mp ?_,t⟩
    rw [Bool.eq_false_iff]
    exact fun b => u ⟨_,row_iff.mp t,(together p.own p.order).mpr r,b⟩
  rintro t ⟨j,h,r,s⟩
  let k : Fin n := ⟨j,h.trans_le p.bound⟩
  have m : k ∈ (stamp x i d).1 :=
    in_rows.mpr ⟨(together p.own p.order).mp r,row_iff.mpr h⟩
  exact Bool.false_ne_true (((together p.own p.order).mpr (in_rows.mp (t m)).1).symm.trans s)

theorem leave_iff (v : big x i.val d = true) (u : d ≤ e) :
    leave x i.val d e = false ↔ big x i.val e = true ∧ stamp x i d = stamp x i e := by
  simp only [leave,decide_eq_false (not_lt.mpr u),Bool.not_false,Bool.true_and,
    Bool.or_eq_false_iff,Bool.not_eq_false',decide_eq_true_eq,dropped_iff p]
  constructor
  · rintro ⟨⟨b,q⟩,r⟩
    refine ⟨b,Prod.ext (Subset.antisymm r (rows_sub
      (fun _ w => earlier p.own p.order u w))) (Fin.ext ?_)⟩
    exact (head_eq p (big_depth p v)).trans (q.trans (head_eq p (big_depth p b)).symm)
  rintro ⟨b,q⟩
  refine ⟨⟨b,?_⟩,by rw [q]⟩
  rw [← head_eq p (big_depth p v),← head_eq p (big_depth p b)]
  exact congrArg Fin.val (congrArg Prod.snd q)

end

/-! The bisection endpoint is exact, including the last frame. -/
section

include p

theorem exit_spec (v : big x i.val d = true) :
    exitAt x i.val d ≤ depth x i.val+1 ∧ leave x i.val d (exitAt x i.val d) = true ∧
    (0 < exitAt x i.val d → leave x i.val d (exitAt x i.val d-1) = false) := by
  apply Bisect.spec
  have h := big_depth p v
  simp [leave,big,show ¬(depth x i.val + 1 < d) by omega]

theorem exit_gt (v : big x i.val d = true) : d < exitAt x i.val d := by
  have l := (exit_spec p v).2.1
  rcases lt_trichotomy d (exitAt x i.val d) with h|h|h
  · exact h
  · exact False.elim (Bool.false_ne_true (((leave_iff p v h.le).mpr
      (by rw [← h];exact ⟨v,rfl⟩)).symm.trans l))
  · simp [leave,h] at l

theorem run_iff (v : big x i.val d = true) (u : d ≤ e) :
    e < exitAt x i.val d ↔ big x i.val e = true ∧ stamp x i d = stamp x i e := by
  have s := exit_spec p v
  constructor
  · intro a
    have l := Nat.le_sub_one_of_lt a
    obtain ⟨w,r⟩ := (leave_iff p v (u.trans l)).mp (s.2.2 (Nat.zero_lt_of_lt a))
    exact ⟨big_early p w l,stable p u l w r⟩
  rintro ⟨w,r⟩
  by_contra! l
  have a := (exit_gt p v).le
  exact Bool.false_ne_true (((leave_iff p v a).mpr
    ⟨big_early p w l,stable p a l w r⟩).symm.trans s.2.1)

end

end

/-! A variable-length output directory with a fixed iteration cap. Each iteration appends one interval or finishes one row. -/
section

abbrev Entry := ℕ × ℕ × ℕ × ℕ
abbrev Index := ℕ × Mem Entry
abbrev Cursor := ℕ × ℕ × Index

def record (x : Cabinet F) (i d : ℕ) : Entry :=
  (i,d,exitAt x i d,label x i d)

def advance (s : Cursor) (b : Entry) : Cursor :=
  (s.1,b.2.2.1,s.2.2.1+1,store s.2.2.2 s.2.2.1 b)

def onward (s : Cursor) : Cursor := (s.1+1,0,s.2.2)
def startAt (x : Cabinet F) (s : Cursor) := max s.2.1 (firstOf x s.1)
def walk (x : Cabinet F) (s : Cursor) : Cursor :=
  if s.1 < count x then
    let d := startAt x s
    if big x s.1 d then advance s (record x s.1 d) else onward s
  else s

def initial : Cursor := (0,0,0,fun _ => (0,0,0,0))
def trace (x : Cabinet F) := scan initial (fun _ s => walk x s)
def capacity (x : Cabinet F) := 5 * count x + 2
def directory (x : Cabinet F) := (trace x (capacity x)).2.2

def hasAt (a : Entry) (i d : ℕ) :=
  a.1 = i ∧ a.2.1 ≤ d ∧ d < a.2.2.1

def precedes (a : Entry) (i d : ℕ) :=
  a.1 < i ∨ a.1 = i ∧ a.2.2.1 ≤ d

def found (y : Index) (i d : ℕ) :=
  ∃ q, q < y.1 ∧ hasAt (y.2 q) i d

structure ListOK (n : ℕ) (x : Cabinet F) (y : Index) : Prop where
  real : ∀ q, q < y.1 → ∃ (i : Fin n) (d : ℕ), Owns x i d ∧ y.2 q = record x i.val d
  prior : ∀ a b, a < b → b < y.1 → precedes (y.2 a) (y.2 b).1 (y.2 b).2.1

structure Progress (n : ℕ) (x : Cabinet F) (s : Cursor) : Prop extends ListOK n x s.2.2 where
  issued : ∀ q, q < s.2.2.1 → precedes (s.2.2.2 q) s.1 s.2.1
  covers : ∀ (j : Fin n) (e : ℕ), Owns x j e → (j.val < s.1 ∨ j.val = s.1 ∧ e < s.2.1) →
    found s.2.2 j.val e

theorem start : Progress n x initial := by
  refine ⟨⟨fun _ h => False.elim (Nat.not_lt_zero _ h),
    fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩,
    fun _ h => False.elim (Nat.not_lt_zero _ h),?_⟩
  simp [initial]

variable {s : Cursor}
theorem before_more {i : ℕ} {a : Entry} (u : precedes a i d) (v : d ≤ e) :
    precedes a i e := u.imp_right fun h => ⟨h.1,h.2.trans v⟩

theorem before_advance {b : Entry} (q : ℕ) (h : q < s.2.2.1) :
    (advance s b).2.2.2 q = s.2.2.2 q := by simp [advance,store,h.ne]

theorem appended {b : Entry} : (advance s b).2.2.2 s.2.2.1 = b := by simp [advance]

end

/-! Every eligible earlier depth is covered, and consecutive interval records appear in row and depth order. -/
section
variable (p : Sound n x)

section

include p

variable {s : Cursor} {y : Index} {q b : ℕ}

theorem emit (r : Progress n x s) (hrow : s.1 < count x) (a : s.1 = i.val) (l : startAt x s = d)
    (u : big x i.val d = true) :
    Progress n x (advance s (record x i.val d)) := by
  have g : s.2.1 ≤ d := by rw [← l];exact le_max_left _ _
  have m : firstOf x i.val ≤ d := by rw [← l,← a];exact le_max_right _ _
  have w := g.trans (exit_gt p u).le
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro q h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with v|v
    · subst q
      exact ⟨i,d,⟨by rw [← a]; exact hrow,m,u⟩,appended⟩
    obtain ⟨j,e,t,b⟩ := r.real q v
    exact ⟨j,e,t,(before_advance q v).trans b⟩
  · intro b c h t
    have y := h.trans_le (Nat.le_of_lt_succ t)
    rw [before_advance b y]
    rcases (Nat.le_of_lt_succ t).eq_or_lt with v|v
    · subst c
      rw [appended]
      exact before_more (a ▸ r.issued b y : precedes _ i.val s.2.1) g
    rw [before_advance c v]
    exact r.prior b c h v
  · intro q h
    rcases (Nat.le_of_lt_succ h).eq_or_lt with v|v
    · subst q
      rw [appended]
      exact Or.inr ⟨a.symm,le_rfl⟩
    rw [before_advance q v]
    exact before_more (r.issued q v) w
  intro j e o f
  change j.val < s.1 ∨ j.val = s.1 ∧ e < exitAt x i.val d at f
  by_cases old : j.val < s.1 ∨ j.val = s.1 ∧ e < s.2.1
  · obtain ⟨q,b,c⟩ := r.covers j e o old
    exact ⟨q,Nat.lt_succ_of_lt b,by rw [before_advance q b]; exact c⟩
  have t : j.val = s.1 := by omega
  refine ⟨s.2.2.1,Nat.lt_succ_self _,?_⟩
  rw [appended]
  refine ⟨a.symm.trans t.symm,?_,(f.resolve_left (by omega)).2⟩
  change d ≤ e
  rw [← l,startAt]
  exact max_le (by omega) (by rw [← t];exact o.first)

theorem moving (r : Progress n x s) (u : big x s.1 (startAt x s) ≠ true) :
    Progress n x (onward s) := by
  refine ⟨r.toListOK,?_,?_⟩
  · intro q v
    have t := r.issued q v
    change precedes (s.2.2.2 q) (s.1+1) 0
    unfold precedes at t ⊢
    omega
  intro j e o f
  have v : j.val ≤ s.1 := by simp [onward] at f;omega
  apply r.covers j e o
  rcases v.eq_or_lt with t|t
  · refine Or.inr ⟨t,?_⟩
    by_contra! y
    apply u
    rw [← t]
    apply big_early p o.wide
    rw [startAt,← t]
    exact max_le y o.first
  exact Or.inl t

theorem progress (r : Progress n x s) : Progress n x (walk x s) := by
  unfold walk
  split
  next h =>
    dsimp only
    split
    next u => exact emit p (i:=⟨_,h.trans_le p.bound⟩) r h rfl rfl u
    next u => exact moving p r u
  exact r

end

/-! Every pair of different output positions has a different stamp. The loop therefore needs only linearly many successful iterations. -/
section

include p

variable {s : Cursor} {y : Index} {q b : ℕ}

theorem separate_keys (u : Owns x i d) (v : Owns x j e)
    (r : precedes (record x i.val d) j.val e) : stamp x i d ≠ stamp x j e := by
  intro h
  obtain rfl := owner_eq p u v h
  have m : exitAt x i.val d ≤ e := (r.resolve_left (lt_irrefl _)).2
  exact not_lt.mpr m ((run_iff p u.wide ((exit_gt p u.wide).le.trans m)).mpr ⟨v.wide,h⟩)

theorem slot_unique (r : ListOK n x y) (u : Owns x i d) (v : Owns x j e)
    (l : q < y.1) (m : b < y.1) (a : y.2 q = record x i.val d)
    (c : y.2 b = record x j.val e) (t : stamp x i d = stamp x j e) : q = b := by
  rcases lt_trichotomy q b with h|h|h
  · have w := r.prior q b h m
    rw [a,c] at w
    exact False.elim (separate_keys p u v w t)
  · exact h
  have w := r.prior b q h l
  rw [a,c] at w
  exact False.elim (separate_keys p v u w t.symm)

theorem size_le (r : ListOK n x y) : y.1 ≤ 4 * count x + 2 := by
  obtain ⟨t,l,b⟩ := limited p
  choose i d h a using (fun q : Fin y.1 => r.real q.val q.isLt)
  let f : Fin y.1 → t := fun q => ⟨stamp x (i q) (d q),b _ _ (h q).wide⟩
  have g : Function.Injective f := fun u v e => Fin.ext (slot_unique p r (h u) (h v)
    u.isLt v.isLt (a u) (a v) (congrArg Subtype.val e))
  have w := Fintype.card_le_of_injective f g
  rw [Fintype.card_fin,Fintype.card_coe] at w
  exact w.trans l

omit p in
theorem increase (u : q ≤ s.1 + s.2.2.1 ∨ count x ≤ s.1) :
    q+1 ≤ (walk x s).1 + (walk x s).2.2.1 ∨ count x ≤ (walk x s).1 := by
  simp only [walk]
  split
  · split <;> simp only [advance,onward] <;> omega
  exact Or.inr (by omega)

end

/-! The output slots and all eligible depths agree in both directions, with a unique slot even when a pivot repeats. -/
section

include p

variable {s : Cursor} {y : Index} {q b : ℕ}

theorem at_step (q : ℕ) : Progress n x (trace x q) ∧
    (q ≤ (trace x q).1 + (trace x q).2.2.1 ∨ count x ≤ (trace x q).1) := by
  induction q with
  | zero => exact ⟨start,Or.inl (Nat.zero_le _)⟩
  | succ q ih => exact ⟨progress p ih.1,increase ih.2⟩

structure Complete (n : ℕ) (x : Cabinet F) (y : Index) : Prop extends ListOK n x y where
  bound : y.1 ≤ 4 * count x + 2
  all : ∀ (i : Fin n) (d : ℕ), Owns x i d → found y i.val d

theorem complete : Complete n x (directory x) := by
  obtain ⟨r,b⟩ := at_step p (capacity x)
  have c := size_le p r.toListOK
  refine ⟨r.toListOK,c,?_⟩
  intro i d a
  apply r.covers i d a
  have := a.small
  unfold capacity at b c ⊢
  omega

theorem exact_slot (r : ListOK n x y) (m : q < y.1) (v : hasAt (y.2 q) i.val d) :
    Owns x i d ∧ ∃ e, y.2 q = record x i.val e ∧ Owns x i e ∧
      e ≤ d ∧ stamp x i e = stamp x i d := by
  obtain ⟨j,e,o,a⟩ := r.real q m
  rw [a] at v
  obtain rfl := (Fin.ext v.1 : j = i)
  obtain ⟨h,t⟩ := (run_iff p o.wide v.2.1).mp v.2.2
  exact ⟨⟨o.small,o.first.trans v.2.1,h⟩,e,a,o,v.2.1,t⟩

end

end

end NR53.Phys.Bands.Level
