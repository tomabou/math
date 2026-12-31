import NR53.PrintFile
import NR53.LevelDirectory

/-! A guarded binary search has the same global logarithmic bound even on dummy addresses outside the physical range. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level.Print
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {z : X → Cabinet F} {a : X → Index} {f : X → File F}
  {u v : X → Roll.Addr} {i j e b k l : X → ℕ} {r s : X → Bool}
  {P Q : X → Prop} [DecidablePred P] [DecidablePred Q]
  {A : I → ℝ} {y : I → X}

def search (x : Cabinet F) : ℝ := logFactor (heightSum x+1)

theorem search_pos (x : Cabinet F) : 1 ≤ search x := by
  unfold search
  exact_mod_cast logFactor_pos _

theorem paid_meet (w : Fixed F f) (b : Fixed F i) (d : Fixed F j) (y : I → X) :
    Paid F y (fun t => meet (f (y t)) (i (y t)) (j (y t)))
      (fun t => search (f (y t)).2.1) := by
  let v := fun t => search (f (y t)).2.1
  have h : Budget v := fun _ => search_pos _
  have l := (b.lt (fixed_width w.snd.fst)).paid y h
  let Y := {t : I // decide (i (y t) < width (f (y t)).2.1) = true}
  have p : Budget (fun t : Y => v t.val) := fun t => h _
  have a := paid_boundary (fun t : Y => (f (y t.val)).2.1)
    (fun t => i (y t.val)) (fun t => j (y t.val))
  have c := ((w.snd.fst.pair (b.pair d)).paid (fun t : Y => y t.val) p).seq
    (a.mono (fun t => Nat.cast_le.mpr (logFactor_mono (Nat.succ_le_succ
      (single_depth (of_decide_eq_true t.property))))))
  apply (Paid.choose (b:=fun t => boundary (f (y t)).2.1 (i (y t)) (j (y t))) (d:=fun _ => 0)
    h l c ((Fixed.num 0).paid _ (fun t => h _))).congr
  intro t
  simp [meet]

end NR53.Phys.Bands.Level.Print
