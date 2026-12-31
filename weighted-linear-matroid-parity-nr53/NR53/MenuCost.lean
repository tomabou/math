import NR53.Dispatch

/-! Charge only the selected same-length routine. The dispatch
itself computes the cube root by a scalar scan. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d L P : ℕ}
namespace Route
variable {x : Input F} {u v : Answer} {a : State F} {y : ℕ × Answer}
open Len
variable [DecidableEq F] {s : ℝ} {W : Input F → ℝ} {g : First F} {k : Group F}
  {I : Type*} {Z : I → ℝ}
namespace MenuCost
variable (m : MenuCost s W g k)

section

include m

theorem paid_group (a : I → State F) (y : I → ℕ × Answer)
    (v : ∀ i, Valid (a i)) (p : ∀ i, 0 < (a i).1.rows)
    (o : ∀ i, Report (a i) (a i).1.rows (y i))
    (l : ∀ i, (y i).1 ≤ (a i).1.rows) (ne : ∀ i, (y i).1 ≠ 1)
    (le : ∀ i, (scale (a i) (y i).1:ℝ) * W (a i).1 ≤ Z i) :
    Paid F (fun i => (entry (a i),y i))
      (fun i => if 2 ≤ scale (a i) (y i).1 then k.run (a i) (y i).1 else (1,(y i).2)) Z := by
  have w (i : I) : W (a i).1 ≤ Z i :=
    (le_mul_of_one_le_left (zero_le_one.trans (m.budget _ (p i)))
      (show 1 ≤ (scale (a i) (y i).1:ℝ) by exact_mod_cast size_pos _ _)).trans (le i)
  have h : Budget Z := fun i => (m.budget _ (p i)).trans (w i)
  have t := Paid.input (F := F) (a := fun i => (entry (a i),y i)) (T := Z)
  have c := t.fst.fst.fst.fst.fst.seq (paid_cubefloor F (fun i => (a i).1.rows)
    h (fun i => (m.rows (a := a i) (p i)).trans (w i)))
  have j := Fixed.var (F := F) (X := ℕ × ℕ)
  have b := (c.pair t.snd.fst).thenFixed
    ((Fixed.num 2).atMost (fixed_size j.fst j.snd)) h
  apply Paid.test (p := fun i => 2 ≤ scale (a i) (y i).1) h b
  · let D := {i // 2 ≤ scale (a i) (y i).1}
    let f : D → SmallCase F := fun i =>
      ⟨(a i,(y i).1),ready (v i) (p i) (o i) (l i) (ne i) i.property⟩
    apply (((t.fst.pair t.snd.fst).pull (fun i : D => i.val)).seq
      ((m.batch.pull f).mono (fun i => le i))).congr
    intro i;rw [ite_eq_left i.property]
  · let D := {i // ¬ 2 ≤ scale (a i) (y i).1}
    apply ((((Fixed.num 1).paid _ h).pair t.snd.snd).pull (fun i : D => i.val)).congr
    intro i;rw [ite_eq_right i.property]

theorem paid_normal (a : I → State F) (y : I → ℕ × Answer)
    (v : ∀ i, Valid (a i)) (p : ∀ i, 0 < (a i).1.rows)
    (o : ∀ i, Report (a i) (a i).1.rows (y i))
    (l : ∀ i, (y i).1 ≤ (a i).1.rows)
    (le : ∀ i, (scale (a i) (y i).1:ℝ) * W (a i).1 ≤ Z i) :
    Paid F (fun i => (entry (a i),y i)) (fun i => dispatch k (a i) (y i)) Z := by
  have h : Budget Z := fun i =>
    (one_le_mul_of_one_le_of_one_le
      (show 1 ≤ (scale (a i) (y i).1:ℝ) by exact_mod_cast size_pos _ _)
      (m.budget _ (p i))).trans (le i)
  have t := Paid.input (F := F) (a := fun i => (entry (a i),y i)) (T := Z)
  have j := Fixed.var (F := F) (X := ℕ)
  apply Paid.test (p := fun i => (y i).1 = 1) h (t.snd.fst.thenFixed (j.eq (.num 1)) h)
  · let D := {i // (y i).1 = 1}
    have w (i : D) : (cubefloor (a i).1.rows:ℝ)*W (a i).1 ≤ Z i.val := by
      have u := le i.val
      rw [scale,i.property,size,Nat.div_one,max_eq_right (cubic_pos (p i))] at u
      exact u
    have e := t.pull (fun i : D => i.val)
    apply (e.snd.fst.pair (e.fst.seq (m.paid_ones (fun i : D => a i)
      (fun i => v i) (fun i => p i) w))).congr
    intro i;rw [dispatch,ite_eq_right (not_lt.mpr (l i)),ite_eq_left i.property]
  · let D := {i // (y i).1 ≠ 1}
    have u := m.paid_group (fun i : D => a i) (fun i => y i)
      (fun i => v i) (fun i => p i) (fun i => o i) (fun i => l i)
      (fun i => i.property) (fun i => le i.val)
    apply ((t.snd.fst.pull (fun i : D => i.val)).pair u).congr
    intro i;rw [dispatch,ite_eq_right (not_lt.mpr (l i)),ite_eq_right i.property]

end

/-! Combining the two subroutines and length one with no new
asymptotic loss. A failed initial search is charged just once. -/
section

include m

theorem charged : Charged s W (menu g k) := by
  refine ⟨m.square,m.thin,m.power,m.cover,?_⟩
  let y := fun i : Entry F => g.run i.val
  let t := fun i : Entry F => dispatch k i.val (y i)
  let T := fun i : Entry F => price (cubefloor i.val.1.rows) W i.val (t i)
  have w (i : Entry F) : W i.val.1 ≤ T i :=
    le_mul_of_one_le_left (zero_le_one.trans (m.budget _ i.property.2))
      (show 1 ≤ (scale i.val (t i).1:ℝ) by exact_mod_cast size_pos _ _)
  have h : Budget T := fun i => (m.budget _ i.property.2).trans (w i)
  have z := Paid.input (F := F) (T := T) (a := fun i : Entry F => entry i.val)
  have a := m.search.mono w
  have d := Fixed.var (F := F) (X := ℕ × ℕ)
  have l := (z.fst.fst.fst.fst.pair a.fst).thenFixed (d.fst.lt d.snd) h
  change Paid F _ t T
  apply Paid.test (p := fun i => i.val.1.rows < (y i).1) h l
  · let D := {i : Entry F // i.val.1.rows < (y i).1}
    have n := (Fixed.num (F := F) 0).paid (fun i : Entry F => entry i.val) h
    apply ((n.pair (n.pair z.fst.snd)).pull (fun i : D => i.val)).congr
    intro i;unfold t;rw [dispatch,ite_eq_left i.property];rfl
  · let D := {i : Entry F // ¬i.val.1.rows < (y i).1}
    have q (i : D) : (scale i.val.val (y i).1:ℝ)*W i.val.val.1 ≤ T i.val := by
      unfold T t
      rw [dispatch,ite_eq_right i.property];exact le_rfl
    exact ((z.pair a).pull (fun i : D => i.val)).seq
      (m.paid_normal (fun i : D => i.val.val) (fun i => y i)
        (fun i => i.val.property.1) (fun i => i.val.property.2)
        (fun i => g.ok _ i.val.property.1 i.val.property.2)
        (fun i => Nat.le_of_not_gt i.property) q)

end

end MenuCost
end Route

end NR53.Ordinary
