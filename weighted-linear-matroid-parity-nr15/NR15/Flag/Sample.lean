import NR15.Flag.Settle

/-! Read every entry at the earlier of its two prescribed clocks.
The selected prefix length and which of the two clocks was earlier can
vary by entry. The baseline may change even after the last affine read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Panel.Sample
open NR53 PartialMove
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {δ : ℝ} {s i j k : ℕ}

abbrev Task (F : Type) := Order F × Mem ℕ × Mem ℕ
def time (x : Task F) (i j : ℕ) :=
  min (length x.1) (min (x.2.1 i) (x.2.2 j))
def mask (x : Order F) (r : Mem ℕ) (V : Grid F) :=
  rectangle (length x) (cols x) (fun k i => if k < r i then V k i else 0)
def masked (x : Task F) (u : Pair F) : Pair F :=
  (mask x.1 x.2.1 u.1,mask x.1 x.2.2 u.2)
def sample (x : Task F) := masked x (read x.1)
def combine (x : Task F) (R : Grid F) :=
  rectangle (rows x.1) (cols x.1)
    (fun i j => base x.1 (time x i j) i j + R i j)
def run (x : Task F) := combine x (applyTo x.1 (sample x))

theorem correct {x : Task F} (v : Plan x.1 s) (l : i < rows x.1) (r : j < cols x.1) :
    run x i j = value x.1 (time x i j) i j := by
  have u := l.trans_le v.flat
  have z := v.read.sum (l:=time x i j) (min_le_left _ _) u r
  rw [zero_add,execute,zero_add] at z
  rw [run,combine,rectangle_in _ l r,value]
  congr 1
  rw [applyTo,wide,job,rectangle_in _ l r,dot]
  dsimp only
  apply Eq.trans _ z.symm
  refine Eq.trans ?_ (prefix_sum (length x.1) (x.2.1 i) (x.2.2 j)
    (fun t => (read x.1).1 t i) (fun t => (read x.1).2 t j))
  apply Finset.sum_congr rfl
  intro t _
  simp only [Panel.transpose,rectangle_in _ l t.isLt,sample,masked,mask,
    rectangle_in _ t.isLt u,rectangle_in _ t.isLt r]

theorem paid_masked (a : 0 ≤ δ) (x : I → Task F × Pair F) (s : I → ℕ)
    (v : ∀ i, Plan (x i).1.1 (s i)) :
    Paid F x (fun i => masked (x i).1 (x i).2) (fun i => bill δ (x i).1.1 (s i)) := by
  have b : Budget (fun i => bill δ (x i).1.1 (s i)) := fun i => (v i).budget a
  have e := (Fixed.var (F:=F) (X:=Task F × Pair F)).fst.fst.fst
  have w := Fixed.var (F:=F) (X:=((Task F × Pair F) × ℕ) × ℕ)
  have y := w.fst.fst
  have c := (w.fst.snd.lt (y.fst.snd.fst.get w.snd)).by_test
    ((y.snd.fst.get w.fst.snd).get w.snd) (.lit 0)
  have d := (w.fst.snd.lt (y.fst.snd.snd.get w.snd)).by_test
    ((y.snd.snd.get w.fst.snd).get w.snd) (.lit 0)
  exact (Fixed.payRect e.fst.snd e.snd c x b (fun i => (v i).panel a)).pair
    (Fixed.payRect e.fst.snd e.snd d x b (fun i => (v i).panel a))


theorem fixed_min {X : Type} {u v : X → ℕ} (a : Fixed F u) (b : Fixed F v) :
    Fixed F (fun i => min (u i) (v i)) :=
  ((a.atMost b).by_test a b).congr (fun _ => (min_def ..).symm)

theorem paid_combine (a : 0 ≤ δ) (x : I → Task F × Grid F) (s : I → ℕ)
    (v : ∀ i, Plan (x i).1.1 (s i)) :
    Paid F x (fun i => combine (x i).1 (x i).2) (fun i => bill δ (x i).1.1 (s i)) := by
  have b : Budget (fun i => bill δ (x i).1.1 (s i)) := fun i => (v i).budget a
  have d := (Fixed.var (F:=F) (X:=Task F × Grid F)).fst.fst.fst
  have m := d.fst.fst
  have w := Fixed.var (F:=F) (X:=((Task F × Grid F) × ℕ) × ℕ)
  have u := w.fst.fst.fst
  have t := fixed_min u.fst.fst.fst.snd
    (fixed_min (u.snd.fst.get w.fst.snd) (u.snd.snd.get w.snd))
  have cell := (((u.fst.snd.snd.get t).get w.fst.snd).get w.snd).add
    ((w.fst.fst.snd.get w.fst.snd).get w.snd)
  exact Fixed.payRect (m.times m) d.snd cell x b
    (fun i => box_le (v i).tall (v i).wide le_rfl le_rfl ((v i).area a))

theorem paid_run (a : 0 < δ) (x : I → Task F) (s : I → ℕ)
    (v : ∀ i, Plan (x i).1 (s i)) :
    Paid F x (fun i => run (x i)) (fun i => bill δ (x i).1 (s i)) := by
  have f := Paid.input.fst.seq (paid_read a (fun i => (x i).1) s v)
  have d := (Paid.input.pair f).seq (paid_masked a.le _ s v)
  have m := (Paid.input.fst.pair d).seq (paid_apply a _ s v)
  exact (Paid.input.pair m).seq (paid_combine a.le _ s v)

end NR15.Flag.Panel.Sample

