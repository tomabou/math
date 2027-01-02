import NR53.RestartTags
import NR53.RestartRange

/-! Generate both partner arrays and the gate scalar by charged lookups. No equality on a vector is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {σ : ℝ}
variable {U : ι → ℝ}

theorem pay_labels (v : ι → Labels × Mem Bool) (b : Room (fun i => (v i).1) U) :
    Paid F v (fun i => ((v i).1.output (v i).2,(v i).1.signal F (v i).2)) U := by
  have z := Paid.input (F:=F) (a:=v) (T:=U)
  have c := (z.fst.pair (z.fst.seq (pay_tags _ b))).pair (pay_ids v b)
  have x := Fixed.var (F:=F) (X:=(Labels × Tags) × Addresses)
  have y := Fixed.var (F:=F) (X:=((Labels × Tags) × Addresses) × ℕ)
  have j := y.fst.snd.snd.fst.get y.snd
  have a := y.fst.fst.fst.snd.fst
  have k := y.fst.snd.snd.snd
  have t := y.fst.fst.snd
  have p := k.get (a.fst.get y.snd)
  have r := k.get (a.snd.snd.get y.snd)
  have u := (t.fst.get j).branch (a.snd.fst.get j)
    ((t.snd.snd.fst.get j).branch (y.fst.fst.fst.snd.snd.fst.get j) j)
  have e := (t.snd.snd.snd.get j).branch (.lit 1) (.lit 0)
  have d (i) : (↑((v i).1.width (v i).2):ℝ) ≤ U i :=
    le_trans (Nat.cast_le.mpr (sort_bound _ _ _)) (b.n i)
  apply c.seq
  have h := x.fst.fst.fst.snd
  have m := x.snd.fst.fst
  exact ((h.fst.payTab (.num 0) p _ b.budget b.p).pair
    ((m.payTab (.num 0) (k.get u) _ b.budget d).pair
    (h.snd.payTab (.num 0) r _ b.budget b.r))).pair (m.payTab (.lit 0) e _ b.budget d)

def linear (z : Labels) : ℝ := z.size + (z.pairs:ℝ) + z.rows + 1

theorem pay_copy (v : ι → Request F) :
    Paid F v (fun i => copy (v i)) (fun i => linear (v i).1) := by
  have b : Room (fun i => (v i).1) (fun i => linear (v i).1) := by
    constructor <;> intro i <;> unfold linear <;> linarith [Nat.cast_nonneg (α:=ℝ) (v i).1.size,
      Nat.cast_nonneg (α:=ℝ) (v i).1.pairs,Nat.cast_nonneg (α:=ℝ) (v i).1.rows]
  have t := Paid.input (F:=F) (a:=v) (T:=fun i => linear (v i).1)
  have z := t.fst.pair t.snd.fst.fst.snd.fst
  exact ((z.seq (pay_ids _ b)).pair t.snd).pair (z.seq (pay_labels _ b))

end NR53.Branched.Restart
