import NR15.Compact.Match

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}


theorem pay_build (v : ι → Mem Bool × ℕ) (q : Budget T)
    (y : ∀ i, ((v i).2:ℝ) ≤ T i) :
    Paid F v (fun i => build (v i).1 (v i).2) T := by
  have w := Fixed.var (X:=(Mem Bool × ℕ) × ℕ) (F:=F)
  have z := Fixed.right.enumerate (w.fst.fst.get w.snd) v q y
  have r := Fixed.var (X:=Ids × ℕ) (F:=F)
  have a := z.seq (Refine.paid_last Fixed.left (r.fst.snd.get r.snd) _ q (fun i =>
    (Nat.cast_le.mpr (built (v i).1 (v i).2).bound).trans (y _)))
  exact (z.pair a).pair Paid.input.fst

abbrev Pair (F : Type) := Directory × Chart F

theorem pay_trim (v : ι → Pair F) (b₀ : Budget T)
    (w : ∀ i, (len (v i).2:ℝ) ≤ T i) (y : ∀ i, (count (v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => trim (v i).1 (v i).2) T := by
  have z := Fixed.var (X:=Pair F) (F:=F)
  have p : Fixed F (fun t : Pair F × ℕ => pointer t.1.1 t.1.2 t.2) := by circuit
  have a : Fixed F (fun t : Pair F × ℕ => coef t.1.2 (row t.1.1 t.2)) := by circuit
  have g : Fixed F (fun t : Pair F × ℕ => old t.1.2 (row t.1.1 t.2)) := by circuit
  have m := z.snd.fst.snd.fst.payTab (.num 0) p v b₀ w
  have f := z.fst.fst.fst.fst.payTab (Fixed.lit 0).empty a v b₀ y
  have u := z.fst.fst.fst.fst.payTab (Fixed.lit 0).empty g v b₀ y
  have x := Paid.input (F:=F) (a:=v) (T:=T)
  exact ((x.fst.fst.fst.fst.pair x.snd.fst.fst.snd).pair x.snd.fst.snd).pair
    ((m.pair f).pair ((((Fixed.int 0).empty.paid v b₀).pair x.snd.snd.snd.fst.snd).pair u))

theorem pay_merge (v : ι → Pair F × Grid F) (b₀ : Budget T)
    (y : ∀ i, (size (v i).1.2:ℝ) ≤ T i) :
    Paid F v (fun i => merge (v i).1.1 (v i).1.2 (v i).2) T := by
  have p : Fixed F (fun t : (Pair F × Grid F) × ℕ =>
      if mask t.1.1.1 t.2 then t.1.2 (whereIs t.1.1.1 t.2) else old t.1.1.2 t.2) := by circuit
  exact (Fixed.var (F:=F) (X:=Pair F × Grid F)).fst.snd.fst.fst.fst.payTab
    (Fixed.lit 0).empty p v b₀ y


end NR15.Compact
