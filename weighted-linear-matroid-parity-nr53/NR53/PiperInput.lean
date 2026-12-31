import NR53.CraneCollect
import NR53.FrostPull

/-! Candidate selection from the current row side or the actual old member list. A strict majority in a group larger than four must meet a row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Borders
open Finset Front Reserve.Bundle
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {i j k n m r s t b : ℕ} {x : I → X} {d e : Ids} {q : Mem Bool}
  {f g : ℕ → Bool} {a : (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {B : I → Index} {D : I → Ids} {S : I → Shelf}
  {v : Mem ℕ} {A : I → (ℕ × ℕ) × Mem ℕ × Mem ℕ}
  {P Q : I → ℕ → Bool} {K : I → ℕ}
open Reserve.Strand

abbrev Kit (F : Type) := (ℕ × Lines) × Filing × Mem (Pile F) × Mem ℕ
abbrev Task (F : Type) := Kit F × ℕ

def whole (z : Task F) := z.1.2.1.2.1 z.2
def owner (z : Task F) (i : ℕ) := decide (z.1.2.1.1 i = z.2)
def child (z : Task F) (i : ℕ) := Strand.pointers z.1.2.2.1 i
def weight (z : Task F) (i : ℕ) := z.1.2.2.2 i
def large (z : Task F) := 4 < (whole z).1.1
instance (z : Task F) : Decidable (large z) := inferInstanceAs (Decidable (4 < (whole z).1.1))

def trial (z : Task F) :=
  largest (owner z) (fun i => (weight z i:ℤ)) z.1.1.1

def maximum (z : Task F) :=
  let d := (whole z).1
  d.2 (largest (fun _ => true) (fun i => (weight z (d.2 i):ℤ)) d.1)

def candidate (z : Task F) := if large z then trial z else maximum z

def kept (y : Task F × ℕ) (i : ℕ) :=
  owner y.1 i && decide (child y.1 i = child y.1 y.2)

def rest (z : Task F) (i : ℕ) :=
  if large z then collect z.1.1.2 (owner z) (kept (z,i)) else
    gather (fun k => !(kept (z,i) k)) blank (whole z).1

def away (z : Task F) := rest z (candidate z)
def fewer (z : Task F) := 2*(away z).1.1 < (whole z).1.1
instance (z : Task F) : Decidable (fewer z) :=
  inferInstanceAs (Decidable (2*(away z).1.1 < (whole z).1.1))

def result (z : Task F) : ℕ × Shelf :=
  if fewer z then (child z (candidate z),away z) else (child z (maximum z),whole z)

def price (z : Task F) :=
  z.1.1.1 + z.1.1.2.1.2 * logFactor z.1.1.2.1.1 + (result z).2.1.1 + 5

/-! Maxima over member lists and filtered row indices use a scalar comparison scan. -/
section
variable {z : Task F}

theorem trial_top (l : i < z.1.1.1) (e : owner z i = true) :
    trial z < z.1.1.1 ∧ owner z (trial z) = true ∧ weight z i ≤ weight z (trial z) := by
  obtain ⟨v,b⟩ := largest_spec (owner z) (fun k => (weight z k:ℤ)) _ _ l e
  refine ⟨?_,v,Nat.cast_le (α:=ℤ) |>.mp b⟩
  rcases largest_bound (owner z) (fun k => (weight z k:ℤ)) z.1.1.1 with t|t
  · exact t
  exact t.trans_lt (Nat.zero_lt_of_lt l)

theorem max_top (e : hit (whole z) i) :
    hit (whole z) (maximum z) ∧ weight z i ≤ weight z (maximum z) := by
  obtain ⟨k,y,rfl⟩ := e
  let h := fun r => (weight z ((whole z).1.2 r):ℤ)
  refine ⟨⟨largest (fun _ => true) h (whole z).1.1,?_,rfl⟩,
    Nat.cast_le (α:=ℤ) |>.mp (largest_spec (fun _ => true) h _ _ y rfl).2⟩
  rcases largest_bound (fun _ => true) h (whole z).1.1 with b|b
  · exact b
  exact b.trans_lt (Nat.zero_lt_of_lt y)

theorem rest_exact (z : Task F) (k : ℕ) : Exact (rest z k) := by
  unfold rest
  split
  · exact collect_exact ..
  exact (gather_spec _ blank_exact _).1

end

/-! The complement is no larger than the returned list. Reading all members is charged only if every member is returned. -/
structure Fit (z : Task F) : Prop where
  valid : Arranged z.1.1.2
  old : large z → Suffix z.1.1.2 (owner z)
  sub : large z → Suffix z.1.1.2 (kept (z,candidate z))
  bound : (away z).1.1 ≤ (whole z).1.1

theorem payment {z : Task F} (h : Fit z) :
    z.1.1.1 ≤ price z ∧ 4 ≤ price z ∧
    (large z → toll z.1.1.2 (owner z) (kept (z,candidate z)) ≤ price z) ∧
    (¬fewer z → (whole z).1.1 ≤ price z) := by
  have e : (away z).1.1 ≤ (result z).2.1.1 := by
    rw [result];split
    · exact le_rfl
    exact h.bound
  unfold price
  refine ⟨by omega,by omega,fun l => ?_,fun l => ?_⟩
  · rw [away,rest,ite_eq_left l] at e
    unfold toll
    omega
  rw [result,ite_eq_right l]
  dsimp only
  omega

/-! Table access and child inspection cost a constant number of scalar operations. -/
section
variable {y : X → Task F} {o : X → ℕ}

theorem fixed_whole (a : Fixed F y) : Fixed F (fun x => whole (y x)) :=
  a.fst.snd.fst.snd.fst.get a.snd

theorem fixed_large (a : Fixed F y) : Fixed F (fun x => decide (large (y x))) :=
  (Fixed.num 4).lt (fixed_whole a).fst.fst

theorem fixed_owner (a : Fixed F y) (b : Fixed F o) :
    Fixed F (fun x => owner (y x) (o x)) :=
  (a.fst.snd.fst.fst.get b).eq a.snd

theorem fixed_child (a : Fixed F y) (b : Fixed F o) :
    Fixed F (fun x => child (y x) (o x)) :=
  fixed_pointers a.fst.snd.snd.fst b

theorem fixed_kept : Testable F (@kept F) := by
  have v := Fixed.var (F:=F) (X:=(Task F × ℕ) × ℕ)
  exact (fixed_owner v.fst.fst v.snd).both
    ((fixed_child v.fst.fst v.snd).eq (fixed_child v.fst.fst v.fst.snd))

end

/-! The scan uses the old list only on bounded groups or when all old members are charged. -/
section
variable {z : I → Task F}

theorem paid_trial (h : Budget T) (v : ∀ i, ((z i).1.1.1:ℝ) ≤ T i) :
    Paid F z (fun i => trial (z i)) T := by
  have a := Fixed.var (F:=F) (X:=Task F × ℕ)
  exact Fixed.var.fst.fst.fst.argmax (fixed_owner a.fst a.snd)
    (a.fst.fst.snd.snd.snd.get a.snd).asInt z h v

theorem paid_maximum (h : Budget T) (v : ∀ i, ((whole (z i)).1.1:ℝ) ≤ T i) :
    Paid F z (fun i => maximum (z i)) T := by
  have a := Fixed.var (F:=F) (X:=Task F × ℕ)
  have d := (fixed_whole (Fixed.var (F:=F) (X:=Task F))).fst
  have k := (fixed_whole a.fst).fst.snd.get a.snd
  have r := d.fst.argmax (.bit true) (a.fst.fst.snd.snd.snd.get k).asInt z h v
  exact ((d.snd.paid z h).pair r).thenFixed (Fixed.left.get Fixed.right) h

theorem paid_candidate (h : Budget T) (v : ∀ i, ((z i).1.1.1:ℝ) ≤ T i)
    (b : ∀ i, (4:ℝ) ≤ T i) :
    Paid F z (fun i => candidate (z i)) T := by
  apply Paid.test (p:=fun i => large (z i)) h ((fixed_large Fixed.var).paid z h)
  · exact ((paid_trial h v).pull Subtype.val).congr (fun i => (ite_eq_left i.property).symm)
  refine (paid_maximum (z:=fun i : {i // ¬large (z i)} => z i)
    (fun i => h i) ?_).congr (fun i => (ite_eq_right i.property).symm)
  intro i
  exact (Nat.cast_le.mpr (le_of_not_gt i.property)).trans (by norm_num;exact b i)

/-! Binary search on the large branch and direct inspection on the small branch share a single conditional program. -/
theorem paid_rest (a : ∀ i, Fit (z i)) (h : Budget T)
    (v : ∀ i, (price (z i):ℝ) ≤ T i) :
    Paid F (fun i => (z i,candidate (z i))) (fun i => away (z i)) T := by
  let g := fun i => (z i,candidate (z i))
  apply Paid.test (p:=fun i => large (z i)) h ((fixed_large Fixed.left).paid g h)
  · let J := {i // large (z i)}
    have y : Testable F (fun w : Task F × ℕ => owner w.1) :=
      fixed_owner Fixed.left.fst Fixed.right
    have e := paid_collect (x:=fun i : J => g i) (T:=fun i : J => T i) Fixed.left.fst.fst.snd y
      fixed_kept (fun i => (a i).valid) (fun i => (a i).old i.property)
      (fun i => (a i).sub i.property)
      (fun i => (Nat.cast_le.mpr ((payment (a i)).2.2.1 i.property)).trans (v i))
    exact e.congr (fun i => (ite_eq_left i.property).symm)
  let J := {i // ¬large (z i)}
  have b : Budget (fun i : J => T i) := fun i => h i
  have w : ∀ i : J, ((whole (z i)).1.1:ℝ)*1 ≤ T i := by
    intro i
    rw [mul_one]
    exact (Nat.cast_le.mpr ((le_of_not_gt i.property).trans (payment (a i)).2.1)).trans (v i)
  have m : Fixed F (fun w : (Task F × ℕ) × ℕ => !(kept w.1 w.2)) :=
    Fixed.neg fixed_kept
  have p := Reserve.paid_gather (f:=fun i : J => fun k => !(kept (g i) k))
    (x:=fun i : J => g i) (V:=fun _ => 1) (fixed_blank.paid _ b)
    ((fixed_whole Fixed.left).fst.paid _ b) b (fun _ => le_rfl) w (m.paid _ (fun _ => le_rfl))
  exact p.congr (fun i => (ite_eq_right i.property).symm)

/-! A conditional paid algorithm from stored tables to both the upper child and the complement list. -/
theorem paid_result (a : ∀ i, Fit (z i))
    (v : ∀ i, (price (z i):ℝ) ≤ T i) :
    Paid F z (fun i => result (z i)) T := by
  have u (i) (m : ℕ) (d : m ≤ price (z i)) : (m:ℝ) ≤ T i :=
    (Nat.cast_le.mpr d).trans (v i)
  have b : Budget T := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _) |>.trans (v i)
  have p := paid_candidate (z:=z) b (fun i => u i _ (payment (a i)).1)
    (fun i => by simpa using u i _ (payment (a i)).2.1)
  have y := (Paid.input.pair p).seq (paid_rest a b v)
  have r : Paid F z (fun i => decide (fewer (z i))) T :=
    (y.pair Paid.input).thenFixed
      (((Fixed.num 2).times Fixed.left.fst.fst).lt (fixed_whole Fixed.right).fst.fst) b
  apply Paid.test (p:=fun i => fewer (z i)) b r
  · have g := (Paid.input.pair p).thenFixed (fixed_child Fixed.left Fixed.right) b
    exact ((g.pair y).pull Subtype.val).congr (fun i => (ite_eq_left i.property).symm)
  let J := {i // ¬fewer (z i)}
  have h : Budget (fun i : J => T i) := fun i => b i
  have m := paid_maximum (z:=fun i : J => z i) h
    (fun i => u _ _ ((payment (a i)).2.2.2 i.property))
  have g := (Paid.input.pair m).thenFixed (fixed_child Fixed.left Fixed.right) h
  exact (g.pair ((fixed_whole Fixed.var).paid _ h)).congr (fun i => (ite_eq_right i.property).symm)

end

end NR53.Reserve.Borders
