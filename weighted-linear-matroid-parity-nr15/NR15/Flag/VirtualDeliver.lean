import NR15.Flag.VirtualConnect
import NR15.Flag.VirtualPaint
import NR15.Flag.VirtualEmit
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 5000
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry
open NR15.Run NR15.Root.Mid NR15.Flag.Glass NR53.Branched
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {δ : ℝ}


open NR53.Postorder.Split

abbrev Mounted (F : Type) := (Shelf F × ℕ) × Table × Mem ℕ
abbrev Delivered (F : Type) := Shelf F × Table × Mem ℕ

def deliver (x : Mounted F) : Delivered F :=
  (changeZ x.1.1 x.1.2,slices x.1.1 x.1.2 x.2.1,slots x.1.1 x.1.2 x.2.1 x.2.2)

def fare (x : Mounted F) : ℕ :=
  bill x.1.1 + x.1.1.old.1*(x.2.1.1+1) +
    (slices x.1.1 x.1.2 x.2.1).1*(x.1.1.width+1) + 1

theorem paid_shift (x : ι → Shelf F × ℕ) (t : Budget T)
    (h : ∀ i, (bill (x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => changeZ (x i).1 (x i).2) T := by
  have a := paid_routes t h
  have b := Fixed.var.fst.paid x t (F:=F)
  have p (i) : ((x i).1.width:ℝ) + (x i).1.old.1 + (roster (x i).1).1 + 1 ≤ T i := by
    apply le_trans _ (h i)
    unfold bill
    push_cast
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity))
  have q := (b.pair a.fst).seq (paid_fees _ t (fun i => by
    change ((x i).1.width:ℝ) ≤ _
    linarith [p i,Nat.cast_nonneg (α:=ℝ) (x i).1.old.1,
      Nat.cast_nonneg (α:=ℝ) (roster (x i).1).1]))
  have r := (a.pair b).seq (paid_tape _ t (fun i => by
    change ((x i).1.old.1:ℝ) ≤ _
    linarith [p i,Nat.cast_nonneg (α:=ℝ) (x i).1.width,
      Nat.cast_nonneg (α:=ℝ) (roster (x i).1).1]) (fun i => by
    change ((roster (x i).1).1:ℝ)*((x i).1.width+1) ≤ _
    apply le_trans _ (h i)
    unfold bill
    push_cast
    rw [mul_comm]
    apply mul_le_mul _ (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) (x i).1.old.1,
      Nat.cast_nonneg (α:=ℝ) (roster (x i).1).1]))
  have e : Fixed F (fun x : Shelf F => x.board) := by circuit
  exact (((b.thenFixed e t).pair q).pair r).pair b.snd

theorem paid_deliver (x : ι → Mounted F) (t : Budget T)
    (h : ∀ i, (fare (x i):ℝ) ≤ T i)
    (v : ∀ i, amount (x i).1.1 (routes (x i).1.1 (x i).1.2) ≤
      (x i).1.1.old.1 + (roster (x i).1.1).1) :
    Paid F x (fun i => deliver (x i)) T := by
  have g {y : ℕ} {i : ι} (u : y ≤ fare (x i)) : (y:ℝ) ≤ T i :=
    (Nat.cast_le.mpr u).trans (h i)
  have c : ∀ i, (bill (x i).1.1:ℝ) ≤ T i := fun i => g (by unfold fare;omega)
  have a := Fixed.var.fst.paid x t (F:=F)
  have b := Fixed.var.snd.paid x t (F:=F)
  have e := a.seq (paid_shift _ t c)
  have m := a.seq (paid_routes t c)
  have o : Fixed F (fun y : Shelf F => y.old.1) := by circuit
  have d := (((a.fst.thenFixed o t).pair b.fst).pair m.snd.fst).seq (Stretch.paid_color _ t
    (fun i => by
      change ((x i).1.1.old.1:ℝ)*((x i).2.1.1+1) ≤ _
      exact_mod_cast g (show (x i).1.1.old.1*((x i).2.1.1+1) ≤ fare (x i) from by
        unfold fare;omega)))
  have f := ((e.thenFixed o t).pair d).seq (Stretch.paid_divide _ t
    (fun i => by
      apply le_trans _ (c i)
      apply Nat.cast_le.mpr
      exact (v i).trans (le_trans (by omega : (x i).1.1.old.1+(roster (x i).1.1).1 ≤
        (x i).1.1.width+(x i).1.1.old.1+(roster (x i).1.1).1+1)
        (Nat.le_mul_of_pos_right _ (by omega))))
    (fun i => by
      change ((slices (x i).1.1 (x i).1.2 (x i).2.1).1:ℝ)+1 ≤ _
      rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add]
      apply g
      unfold fare
      have := Nat.le_mul_of_pos_right (slices (x i).1.1 (x i).1.2 (x i).2.1).1
        (show 0 < (x i).1.1.width + 1 from by omega)
      omega))
  have w : Fixed F (fun y : Shelf F => y.width) := by circuit
  refine e.pair (f.pair ((((a.fst.thenFixed w t).pair f).pair
    (d.pair (m.snd.fst.pair b.snd))).seq (Stretch.paid_indices _ t ?_)))
  intro i
  change ((slices (x i).1.1 (x i).1.2 (x i).2.1).1:ℝ)*((x i).1.1.width+1) ≤ _
  exact_mod_cast g (show (slices (x i).1.1 (x i).1.2 (x i).2.1).1*((x i).1.1.width+1) ≤
    fare (x i) from by unfold fare;omega)

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit.Registry

