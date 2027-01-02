import NR53.InitLabPeriodChild
import NR53.PopulationCost
import NR53.RollPopCost

/-! One indexed read suffices for a length or a label. The depth scan uses only scalar comparisons and additions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}

theorem fixed_length {f : X → Pile F} {j : X → ℕ} (b : Fixed F f) (a : Fixed F j) :
    Fixed F (fun x => lengthAt (f x) (j x)) :=
  Fixed.by_test (a.eq (.num 0)) b.fst (b.snd.snd.get (b.snd.fst.dec a)).fst

theorem fixed_label {f : X → Cabinet F} {j d : X → ℕ}
    (b : Fixed F f) (a : Fixed F j) (e : Fixed F d) :
    Fixed F (fun x => label (f x) (j x) (d x)) := by
  have y := b.snd.get a
  exact Fixed.by_test (e.eq (.num 0)) (b.fst.fst.fst.fst.snd.fst.get a)
    (y.snd.snd.get (y.snd.fst.dec e)).snd.fst

theorem fixed_descend {f : X → Pile F} {d : X → ℕ} {q : X → ℕ × ℕ}
    (b : Fixed F f) (a : Fixed F d) (e : Fixed F q) :
    Fixed F (fun x => descend (d x) (f x) (q x)) := by
  have v := e.snd.inc (fixed_length b e.fst)
  have l := (e.fst.lt b.snd.fst).both (v.leN ((Fixed.num 4).times a))
  exact (l.branch ((e.fst.inc (.num 1)).pair v) e).congr (by intro x;simp [descend])

theorem scan_depth (h : Pile F) (D t : ℕ) : (measure D h t).1 ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    change (descend D h (measure D h t)).1 ≤ _
    unfold descend
    split
    · exact Nat.succ_le_succ ih
    exact ih.trans (Nat.le_succ _)

theorem price_scan (x : Cabinet F) (i t : ℕ) :
    scan (x.1.1.1.2 i) (fun k p => p + Phys.adjust i (label x i k) (lengthAt (x.2 i) k)) t =
      priceAt x t i := by
  induction t with
  | zero => simp [scan,priceAt]
  | succ t ih => rw [scan,ih,priceAt,priceAt,sum_range_succ,add_assoc]

end NR53.Branched.Rescan.Period
