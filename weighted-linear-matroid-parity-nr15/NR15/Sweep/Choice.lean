import NR15.Sweep.Blocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sweep

open NR53 NR53.Windows NR53.Nested Finset
open NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Batch F} {i j n m c p : ℕ} {δ : ℝ}

def result (x : Batch F) := if step x ≤ side x then Interval.run (fit x) else sparse x

theorem Good.correct (a : Good x n c p) (u : i < rows x) (v : j < cols x) :
    result x i j = dot x.2.2.1 x.2.2.2 (rank x) i j := by
  unfold result
  split
  · rename_i h
    exact Interval.correct (a.large h).sized (a.large h).toSupported u v
  · exact Short.correct (ready a.toSupported) u v

theorem fixed_side : Fixed F (fun x : Batch F => side x) := by
  have f := (Fixed.var (F:=F) (X:=Batch F)).fst.fst
  exact (f.snd.dec (f.snd.dec f.fst)).congr (fun x => by unfold side rows cols; omega)

theorem fixed_fit : Fixed F (fun x : Batch F => fit x) := by
  have f := Fixed.var (F:=F) (X:=Batch F)
  exact (f.fst.fst.pair (((fixed_side (F:=F)).quot
    (f.fst.snd.fst.times (.num 1))).pair f.fst.snd.snd)).pair f.snd

theorem paid_result (q : 0 < δ) (x : I → Batch F) (n c p : I → ℕ)
    (d : ∀ i, Good (x i) (n i) (c i) (p i)) :
    Paid F x (fun i => result (x i)) (fun i => rate δ (x i) (n i) (c i) (p i)) := by
  let t := fun i => rate δ (x i) (n i) (c i) (p i)
  have h : Budget t := fun i => (Nat.one_le_cast.mpr (show 1 ≤ bill (x i) (n i) (c i) (p i)
    by unfold bill prep; omega)).trans ((d i).room q.le)
  have f := Fixed.var (F:=F) (X:=Batch F)
  refine Paid.test (p:=fun i => step (x i) ≤ side (x i)) h
    ((f.fst.snd.fst.atMost fixed_side).paid x h) ?_ ?_
  · let j := fun i : { i // step (x i) ≤ side (x i) } => i.val
    refine ((fixed_fit.paid (fun i => x (j i)) (h.pull j)).seq
      ((Interval.paid_bound q (fun i => fit (x (j i))) (fun i => n (j i))
      (fun i => step (x (j i))) (fun _ => 1) (fun i => c (j i)) (fun i => p (j i))
      (fun i => (d (j i)).large i.property)).mono (fun i => (d (j i)).full q.le))).congr ?_
    exact fun i => (ite_eq_left i.property).symm
  · let j := fun i : { i // ¬ step (x i) ≤ side (x i) } => i.val
    refine ((pay_sparse (fun i => x (j i)) (fun i => c (j i)+p (j i))
      (fun i => (d (j i)).loads)).mono
      (fun i => (d (j i)).sparse q.le i.property)).congr ?_
    exact fun i => (ite_eq_right i.property).symm


end NR15.Sweep
