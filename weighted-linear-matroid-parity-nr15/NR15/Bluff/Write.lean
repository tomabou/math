import NR15.Bluff.Book

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bluff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run NR15.Ledge
open NR53.Phys.Bands.Level (boundary depth)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b : ℕ}
  {x : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {s : Ids} {f : Mem Bool}
  {I : Type*} {X Y : Type} {a : I → X} {T U V : I → ℝ} {p : I → Cabinet F}
  {h : I → Ids} {c k e : I → ℕ} {o : I → Mem ℕ}
set_option maxHeartbeats 700000

variable {D : I → Book F}
def work (a : Book F) : ℝ :=
  ((a.2.1.1:ℝ)+Level.count a.1+1)*logFactor (heightSum a.1+1)
theorem work_ok (a : Book F) : 1 ≤ work a := by
  apply one_le_mul_of_one_le_of_one_le (by simp <;> positivity)
  exact_mod_cast logFactor_pos _

theorem line_paid (bt : Budget T)
    (p₀ : ∀ i, (D i).2.1.1 * probe (D i).1 (k i) ≤ T i)
    (p₁ : ∀ i, Level.count (D i).1 * probe (D i).1 (k i) ≤ T i) :
    Paid F (fun i => (D i,k i)) (fun i => line (D i) (k i)) T := by
  let q := fun i => (D i,k i)
  have t : Fixed F (fun r : Book F × ℕ => (r.1.1,r.2,r.1.2.1)) := by circuit
  have a := (t.paid q bt).seq (peak_paid (h:=fun i => (D i).2.1) (p:=fun i => (D i).1) bt p₀)
  have b : Fixed F (fun r : (Book F × ℕ) × ℕ =>
      (r.1.1.1,r.1.2,r.2,Level.count r.1.1.1)) :=
    Fixed.var.fst.fst.fst.pair (Fixed.var.fst.snd.pair (Fixed.var.snd.pair
      (Level.fixed_count Fixed.var.fst.fst.fst)))
  have g := ((Paid.input.pair a).thenFixed b bt).seq (base_paid
    (p:=fun i => (D i).1) (e:=fun i => Level.count (D i).1)
    (c:=fun i => peak (D i).1 (k i) (D i).2.1) bt p₁)
  have y := (Level.fixed_depth (F:=F) (X:=Book F × ℕ) Fixed.var.fst.fst Fixed.var.snd).paid q bt
  have f : Fixed F (fun r : (Book F × ℕ) × ℕ × ℕ =>
      max 4 (max (r.2.1 + left r.1.1.2.2 r.1.2 + 1) (r.2.2 + 2 - right r.1.1.2.2 r.1.2))) := by
    unfold left right choose
    circuit
  exact (Paid.input.pair (g.pair y)).thenFixed f bt

theorem table_paid (bt : Budget T) (p₀ : ∀ i, Level.width (D i).1 * work (D i) ≤ T i) :
    Paid F D (fun i => table (D i)) T := by
  let w := fun i => Level.width (D i).1
  have b : Budget (fun i => work (D i)) := fun _ => work_ok _
  apply Paid.pair (Fixed.var.snd.snd.snd.fst.paid D bt)
  apply Paid.tabulate (n:=w) (base:=fun _ => 0) (f:=fun i => line (D i)) bt b 1
    (by simpa using p₀) ((Level.fixed_width Fixed.var.fst).paid D bt) ((Fixed.num 0).paid _ bt)
  apply line_paid (D:=fun j : Tick w => D j.1) (k:=fun j => j.2.val) (b.pull Sigma.fst)
  all_goals
    intro j
    unfold work probe
    apply mul_le_mul _ (Nat.cast_le.mpr (logFactor_mono
      (Nat.succ_le_succ (Level.single_depth (x:=(D j.1).1) j.2.isLt)))) (by positivity) (by positivity)
    linarith [Nat.cast_nonneg (α:=ℝ) (Level.count (D j.1).1),
      Nat.cast_nonneg (α:=ℝ) (D j.1).2.1.1]


end NR15.Bluff
