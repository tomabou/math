import NR15.Flag.Unpack
import NR15.Run.Compile

/-! Execute the reverse timestamp pass and its probes from physical
piles only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Unpack
open NR53 NR53.Front NR53.Wedge.Spin.Deferred.Ledger.Pack
open NR53.Phys.Reader.Collect.Balance
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}

def layer (x : Layout) (k : ℕ) : Mem ℕ :=
  tab 0 x.2.1 (fun i => if (x.2.2 k).2.2.2.2 i then 0 else k+1)
def levels (x : Layout) := tab (fun _ => 0) x.1 (layer x)

theorem span_one (x : Layout) : 1 ≤ span x := area_budget ..

theorem span_first (x : Layout) : (x.1:ℝ)+1 ≤ span x :=
  le_mul_of_one_le_right (by positivity) (by simp)

theorem span_second (x : Layout) : (x.2.1:ℝ)+1 ≤ span x :=
  le_mul_of_one_le_left (by positivity) (by simp)

theorem paid_levels (x : I → Layout) :
    Paid F x (fun i => levels (x i)) (fun i => span (x i)) := by
  let W i := ((x i).2.1:ℝ)+1
  have b : Budget (fun i => span (x i)) := fun _ => span_one _
  have h : Budget W := fun _ => by unfold W;simp
  have y := Paid.input (F:=F) (a:=x) (T:=fun i => span (x i))
  refine Paid.tabulate (n:=fun i => (x i).1) (f:=fun i => layer (x i)) b h 1
    (fun i => ?_) y.fst ((Fixed.num 0).empty.paid _ b) ?_
  · rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (h.nonneg _)
  let v := Fixed.var (F:=F) (X:=Layout × ℕ)
  let w := Fixed.var (F:=F) (X:=(Layout × ℕ) × ℕ)
  let a := w.fst.fst.snd.snd.get w.fst.snd
  exact v.fst.snd.fst.payTab (.num 0)
    ((a.snd.snd.snd.snd.get w.snd).branch (.num 0) (w.fst.snd.inc (.num 1)))
      _ (fun j => h _) (fun _ => le_add_of_nonneg_right zero_le_one)

theorem paid_tape (x : I → Layout) :
    Paid F x (fun i => tape (x i)) (fun i => span (x i)) := by
  have b : Budget (fun i => span (x i)) := fun _ => span_one _
  let v := Fixed.var (F:=F) (X:=Layout)
  let w := Fixed.var (F:=F) (X:=Layout × ℕ)
  have p := v.fst.inc (.num 1)
  have l (i) : (( (x i).1+1:ℕ):ℝ) ≤ span (x i) := by push_cast;exact span_first _
  have g := p.payTab ((Fixed.num 0).pair (.num 0)) ((Fixed.num 0).pair w.snd) x b l
  have y := (w.fst.snd.snd.get (w.snd.dec (.num 1))).snd.snd.snd.fst
  have c := p.payTab (.int 0) (Fixed.by_test (w.snd.eq (.num 0)) (.int 0) y) x b l
  exact (Paid.input.fst.pair g).pair (c.pair (paid_levels x))

theorem paid_clock (x : I → Layout) :
    Paid F x (fun i => clock (x i)) (fun i => span (x i)) := by
  have h := paid_ages (F:=F) (fun i => (tape (x i),(x i).2.1))
  exact ((paid_tape x).pair Paid.input.snd.fst).seq
    (h.mono (fun i => by unfold area span;rw [mul_comm];exact le_rfl))

abbrev Input (F : Type) := Layout × Mem (Pile F)

theorem paid_columns (x : I → Input F) (h : Budget T)
    (q : ∀ i j, j < (x i).1.2.1 → (logFactor ((x i).2 j).2.1:ℝ) ≤ T i) :
    Paid F x (fun i => columns (x i).1 (x i).2)
      (fun i => span (x i).1 * T i) := by
  let a i := span (x i).1 * T i
  have l (i) : span (x i).1 ≤ a i :=
    le_mul_of_one_le_right (zero_le_one.trans (span_one _)) (h i)
  have b : Budget a := fun i => (span_one _).trans (l i)
  have v := Paid.input (F:=F) (a:=x) (T:=a)
  have p := v.fst.seq ((paid_clock _).mono l)
  let u i : ProbeData F := ((x i).2,(x i).1.2.1,(x i).1.1,clock (x i).1)
  have m := (v.snd.pair (v.fst.snd.fst.pair (v.fst.fst.pair p))).seq
    (paid_probes u h q)
  let w := Fixed.var (F:=F) (X:=Layout × Grid F)
  let g := Fixed.var (F:=F) (X:=((Layout × Grid F) × ℕ) × ℕ)
  let k := g.fst.fst.fst.snd.snd.get g.fst.snd
  let c := (g.fst.fst.snd.get g.fst.snd).get g.snd
  apply (v.fst.pair m).seq
  apply w.fst.fst.payRect w.fst.snd.fst (Fixed.by_test (g.snd.eq k.fst) (.lit 1) c) _ b
  intro i
  refine ⟨(le_add_of_nonneg_right zero_le_one).trans ((span_first _).trans (l i)),
    (le_add_of_nonneg_right zero_le_one).trans ((span_second _).trans (l i)),?_⟩
  exact le_trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (le_add_of_nonneg_right zero_le_one) (by positivity) (by positivity)) (l i)

end NR15.Flag.Unpack

