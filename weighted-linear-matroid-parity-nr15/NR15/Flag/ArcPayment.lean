import NR15.Flag.ArcMatrix
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

def charge (s : ℝ) (x : Data F) := wideTime s x.1.2.1.d (x.1.2.1.d + x.2.1)

theorem pay_block (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 ≤ s)
    (y : ι → Data F) (h : ∀ i, 0 < (y i).1.2.1.d) :
    Paid F y (fun i => block (y i)) (fun i => charge s (y i)) := by
  let T := fun i => charge s (y i)
  let n := fun x : Data F => x.1.2.1.d
  let m := fun x : Data F => n x+x.2.1
  have le (i) : n (y i) ≤ m (y i) := Nat.le_add_right _ _
  have c (i) : (n (y i):ℝ) ≤ T i ∧ (m (y i):ℝ) ≤ T i ∧
      (n (y i):ℝ)*m (y i) ≤ T i := by
    have d : (n (y i):ℝ)*m (y i) ≤ T i := wide_cover (h i) hs
    have z : (1:ℝ) ≤ n (y i) := by exact_mod_cast h i
    have w : (n (y i):ℝ) ≤ m (y i) := Nat.cast_le.mpr (le i)
    have a := (le_mul_of_one_le_left (Nat.cast_nonneg _) z).trans d
    exact ⟨w.trans a,a,d⟩
  have b : Budget T := fun i => (show (1:ℝ) ≤ n (y i) by exact_mod_cast h i).trans (c i).1
  have fn : Fixed F n := by unfold n; circuit
  have fm : Fixed F m := by unfold m n; circuit
  have ft : Fixed F (fun a : (Data F × ℕ) × ℕ =>
      a.1.1.1.2.1.contact a.1.2 (a.1.1.2.2 a.2)) := by circuit
  have q : Paid F y (fun i => matrix (y i)) T := fn.payRect fm ft y b c
  have x := Fixed.var (F:=F) (X:=Data F)
  have u := Fixed.var (F:=F) (X:=Data F × ℕ)
  have idx := x.snd.fst.bucket (u.fst.snd.snd.get u.snd) (.bit true) y b
    (fun i => (Nat.cast_le.mpr (Nat.le_add_left (y i).2.1 (n (y i)))).trans (c i).2.1)
  have ret : Paid F y y T := Paid.input
  have j : Paid F y (fun i => job (y i)) T :=
    ((fn.pair fn).paid y b).pair (ret.fst.snd.snd.snd.pair q)
  have k := (j.pair (fm.paid y b)).seq (P.wide hs (fun i => job (y i)) (fun i => m (y i))
    h le (fun _ => le_rfl) (fun _ => le_rfl))
  exact (ret.fst.pair idx).pair k

end NR15.Canvas.Arc

