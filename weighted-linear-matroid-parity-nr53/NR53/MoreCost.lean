import NR53.ScanArray
import NR53.Dense

/-! Single-entry programs for both array layouts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Module Skew
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {a : Roster}
variable {I : Type*} [DecidableEq F] {s : ℝ} {T' : I → ℝ}

theorem fixed_basic : Fixed F (fun x : (((Input F × Roster) × ℕ) × ℕ) =>
    basicCell x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have u := Fixed.var (F := F) (X := (((Input F × Roster) × ℕ) × ℕ))
  have i := u.fst.snd
  have k := u.snd
  have a := u.fst.fst.snd
  have d := (Fixed.num 2).times a.fst.fst
  have b := a.fst.snd.get (k.quot (.num 2))
  have g := ((Fixed.num 2).times b).inc (k.rem (.num 2))
  exact Fixed.by_test (k.lt d) ((u.fst.fst.fst.snd.fst.get i).get g)
    (Fixed.by_test (i.eq (a.snd.fst.snd.get (k.dec d))) (.lit 1) (.lit 0))

theorem fixed_rows {X : Type} {b : X → Roster} (u : Fixed F b) :
    Fixed F (fun x => rowCount (b x)) :=
  (Fixed.num 2).times (u.fst.fst.inc u.snd.fst.fst)

theorem fixed_count {X : Type} {b : X → Roster} (u : Fixed F b) :
    Fixed F (fun x => count (b x)) :=
  (fixed_rows u).inc ((Fixed.num 2).times u.snd.snd.fst)

theorem fixed_gate {X : Type} {b : X → Roster} {i : X → ℕ}
    (u : Fixed F b) (v : Fixed F i) : Fixed F (fun x => isGate (b x) (i x)) :=
  (((v.lt ((Fixed.num 2).times u.fst.fst)).neg).both (v.lt (fixed_rows u))).both
    ((v.rem (.num 2)).eq (.num 1))

theorem fixed_entry : Fixed F (fun x : (((Roster × Grid F) × ℕ) × ℕ) =>
    entry x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have u := Fixed.var (F := F) (X := (((Roster × Grid F) × ℕ) × ℕ))
  have i := u.fst.snd
  have j := u.snd
  have a := u.fst.fst.fst
  have r := fixed_rows a
  have d := (Fixed.num 2).times a.fst.fst
  have m := Fixed.by_test (i.lt d) i (a.fst.fst.inc (i.quot (.num 2)))
  have b := a.snd.snd.snd.get ((j.dec r).quot (.num 2))
  have g := ((Fixed.num 2).times b).inc (j.rem (.num 2))
  exact Fixed.by_test (j.lt r) (.lit 0)
    ((fixed_gate a i).branch (.lit 0) ((u.fst.fst.snd.get m).get g))

theorem paid_roster (x : I → State F) (h : Budget T')
    (d : ∀ i, ((x i).1.rows:ℝ) ≤ T' i) (v : ∀ i, ((x i).1.pairs:ℝ) ≤ T' i) :
    Paid F x (fun i => roster (x i)) T' := by
  have u := Fixed.var (F := F) (X := State F)
  have z := Fixed.var (F := F) (X := State F × ℕ)
  have t := z.fst.snd.fst.get z.snd
  exact (u.fst.fst.snd.enumerate t x h v).pair
    ((u.fst.fst.fst.enumerate (z.fst.snd.snd.get z.snd) x h d).pair
      (u.fst.fst.snd.enumerate t.neg x h v))

theorem paid_materialize (a : I → Roster) (C : I → Grid F) (h : Budget T')
    (b : ∀ i, ((count (a i):ℝ)+1)*((rowCount (a i):ℝ)+1) ≤ T' i) :
    Paid F (fun i => (a i,C i)) (fun i => materialize (a i) (C i)) T' := by
  let x := fun i => (a i,C i)
  have u := Fixed.var (F := F) (X := Roster × Grid F)
  have q := Fixed.var (F := F) (X := (Roster × Grid F) × ℕ)
  have n := fixed_count u.fst
  have m := fixed_rows u.fst
  have l (i : I) : (rowCount (a i):ℝ) ≤ T' i ∧ (count (a i):ℝ) ≤ T' i ∧
      (rowCount (a i):ℝ)*count (a i) ≤ T' i := by
    have := b i
    refine ⟨?_,?_,?_⟩ <;> nlinarith [Nat.cast_nonneg (α := ℝ) (count (a i)),
      Nat.cast_nonneg (α := ℝ) (rowCount (a i))]
  have v := n.payTab (.num 0)
    (((Fixed.num 2).times (q.snd.quot (.num 2))).inc (.num 1)) x h (fun i => (l i).2.1)
  have w := n.payTab (.lit 0) ((fixed_gate q.fst.fst q.snd).branch (.lit 1) (.lit 0))
    x h (fun i => (l i).2.1)
  exact ((n.pair m).paid x h).pair (v.pair ((m.payRect n fixed_entry x h l).pair w))

/-! A completed basis may be checked for maximal cardinality in
one wide change of coordinates followed by a linear scan of the table. -/
section
open Elim

def spanSize (x : Input F) := x.rows+2*x.pairs
def area (a : Roster) : ℝ := (count a + 1:ℝ) * (rowCount a + 1:ℝ)

omit [DecidableEq F] in
theorem area_bound (x : State F) (h : Valid x) (b : 0 < x.1.rows) :
    area (roster x) ≤ 9*((x.1.rows:ℝ)*spanSize x.1) := by
  obtain ⟨o⟩ := h.order
  have := o.total
  have := o.rows
  have m : count (roster x)+1 ≤ 3*spanSize x.1 := by unfold count rowCount spanSize; omega
  have n : rowCount (roster x)+1 ≤ 3*x.1.rows := by unfold rowCount; omega
  calc
    _ ≤ ((3*spanSize x.1:ℕ):ℝ)*((3*x.1.rows:ℕ):ℝ) := by
      unfold area; exact_mod_cast Nat.mul_le_mul m n
    _ = _ := by push_cast; ring

theorem paid_table (a : I → Roster) (C : I → Grid F) :
    Paid F (fun i => (a i,C i)) (fun i => materialize (a i) (C i))
      (fun i => area (a i)) :=
  paid_materialize a C (fun i => one_le_mul_of_one_le_of_one_le
    (by simp) (by simp)) (fun _ => le_rfl)

variable (x : I → State F)
local notation "R" => (fun i => Input.rows (Prod.fst (x i)))
local notation "N" => (fun i => spanSize (Prod.fst (x i)))
local notation "H" => (bill s R N)

theorem paid_coords (d : Dense F s R N) :
    Paid F x (fun i => (roster (x i),coords (x i).1 (roster (x i)))) H := by
  have u := Fixed.var (F := F) (X := State F)
  have r := u.fst.fst.fst
  have n := r.inc ((Fixed.num 2).times u.fst.fst.snd)
  have hi := d.budget
  have size := r.paid x hi
  have l (i : I) : ((x i).1.pairs:ℝ) ≤ H i := by
    have a : (x i).1.pairs ≤ N i := by dsimp only [spanSize]; omega
    exact (Nat.cast_le.mpr a).trans ((box_le (d.pos i) ((d.pos i).trans_le (d.box i))
      le_rfl le_rfl (wide_cover (d.pos i) d.gt.le)).2.1)
  have w := paid_roster x hi (fun i => (d.square i).1) l
  have q := Fixed.var (F := F) (X := Input F × Roster)
  have z := ((u.fst.paid x hi).pair w).seq (q.fst.fst.fst.payRect q.fst.fst.fst
    fixed_basic _ hi d.square)
  have v := (d.invert size z).snd
  have j := (size.pair size).pair (v.pair (u.fst.snd.fst.paid x hi))
  exact w.pair ((j.pair (n.paid x hi)).seq (d.prod.wide d.gt.le _ N d.pos d.box
    (fun _ => le_rfl) (fun _ => le_rfl)))

end

end NR53.Ordinary
