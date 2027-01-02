import NR15.Tier.FoldExtra
/-! The work of a complete directory scan or axis scan, including
the bisection at each physical axis, fits the per-entry budget. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

variable {I : Type*} {X Y : Type} {u : I → Cabinet F} {t : I → ℕ} (p₀ : ∀ i, Level.Sound (t i) (u i))

def unit (x : Cabinet F) : ℝ := 6 * Level.workRate x
def slots (u : I → Cabinet F) (i : I) := (Level.directory (u i)).1

theorem cap (p : Level.Sound n x) : (Level.directory x).1 ≤ Level.capacity x := by
  have := (Level.complete p).bound
  unfold Level.capacity
  omega

theorem unit_work (x : Cabinet F) : Level.workRate x ≤ unit x :=
  le_mul_of_one_le_left (zero_le_one.trans ((Level.scan_ge _).trans (Level.work_ge _)))
    (by norm_num)

theorem unit_budget (x : Cabinet F) : 1 ≤ unit x :=
  (Level.scan_ge _).trans ((Level.work_ge _).trans (unit_work _))

theorem unit_width (x : Cabinet F) : (Level.width x : ℝ) ≤ unit x :=
  (Level.width_le _).trans ((Level.work_ge _).trans (unit_work _))

theorem unit_slots (p : Level.Sound n x) : ((Level.directory x).1:ℝ) ≤ unit x := by
  refine (Nat.cast_le.mpr (cap p)).trans ?_
  have h := Level.work_ge x
  unfold Level.scanRate at h
  unfold Level.capacity unit
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) (Level.width x),Nat.cast_nonneg (α:=ℝ) (Level.count x)]

theorem rate_slots (p : Level.Sound n x) : ((Level.directory x).1:ℝ) ≤ Level.rate x :=
  (Nat.cast_le.mpr (cap p)).trans
    (le_mul_of_one_le_right (by positivity) ((Level.scan_ge _).trans (Level.work_ge _)))

include p₀ in
theorem pay_book :
    Paid F (fun i => Uncut.thin (u i)) (fun i => book (u i)) (fun i => Level.rate (u i)) := by
  have a := Level.paid_directory (fun i => Uncut.thin (u i))
    (fun i => (p₀ i).bound.trans_eq (p₀ i).dim.symm)
  exact Paid.input.pair ((a.mono (fun i => (thin_data (u i)).2.le)).congr
    (fun i => (thin_data (u i)).1))

include p₀ in
theorem pay_slots {z : I → X} {base : Y} {f : I → ℕ → Y}
    (c : Fixed F (fun _ : X => base))
    (s : Paid F z (slots u) (fun i => Level.rate (u i)))
    (h : Paid F (fun j : Tick (slots u) => (z j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => unit (u j.1))) :
    Paid F z (fun i => tab base (slots u i) (f i)) (fun i => Level.rate (u i)) := by
  have b : Budget (fun i => Level.rate (u i)) := fun _ => Level.rate_ge _
  refine Paid.tabulate (base:=fun _ => base) (n:=slots u) (f:=f)
    b (fun _ => unit_budget _) 6 ?_ s (c.paid z b) h
  intro i
  simp only [slots,unit,Level.rate,Nat.cast_ofNat]
  rw [← mul_assoc,mul_comm _ (6:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (cap (p₀ i)))
    (zero_le_one.trans ((Level.scan_ge _).trans (Level.work_ge _)))) (by norm_num)

theorem pay_level (x : I → Cabinet F) (q : ∀ i, Slot (x i))
    (p : ∀ i, Level.Sound (t i) (x i)) :
    Paid F (fun i => (book (x i),(q i).val))
      (fun i => logFactor (scale (book (x i)) (q i).val)) (fun i => unit (x i)) := by
  let y := fun i => (book (x i),(q i).val)
  have b : Budget (fun i => unit (x i)) := fun _ => unit_budget _
  have a : Fixed F (fun z : (Book F × ℕ) × ℕ => inHead z.1.1 z.1.2 z.2) := by circuit
  have e := Fixed.enumerate (Level.fixed_width Fixed.var.fst.fst) a y b (fun i => unit_width (x i))
  let s := fun i => scale (book (x i)) (q i).val
  have c : Paid F y (fun i => (s i : ℤ)) (fun i => unit (x i)) := by
    exact (e.fst.thenFixed ((Fixed.var.dec (.num 2)).scale (.int 1)) b).congr
      (fun _ => mul_one _)
  refine c.seq (paid_log F s b ?_)
  intro i
  have w : logFactor (s i) = lev (p i) (q i) := by
    rw [logFactor,show s i + 2 = _ from scale_eq (p i) (q i)]
    rfl
  rw [w]
  have m := card_le_univ (Body (p i) (q i))
  rw [Fintype.card_fin] at m
  exact (Nat.cast_le.mpr ((Nat.log_le_self 2 _).trans (m.trans_eq (p i).dim.symm))).trans (unit_width _)

include p₀ in
theorem pay_levels :
    Paid F (fun i => book (u i)) (fun i => levels (book (u i))) (fun i => Level.rate (u i)) := by
  apply pay_slots (z:=fun i => book (u i)) (f:=fun i j => logFactor (scale (book (u i)) j)) p₀ (.num 0)
    (Fixed.var.snd.fst.paid _ (fun _ => Level.rate_ge _))
  exact pay_level (I:=Tick (slots u)) (t:=fun j => t j.1) (fun j => u j.1) (fun j => j.2) (fun j => p₀ j.1)

end NR15.Tier.Fold
