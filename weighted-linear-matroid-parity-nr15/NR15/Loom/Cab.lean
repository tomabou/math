import NR15.Loom.Post
import NR15.Loom.Window
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Loom

open NR53 NR53.Front NR15.Rake Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X V : Type} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {y : Drive F} {z : MapData F} {f : Mem ℕ}

theorem pay_arm (x : ι → Cabinet F) (z : ∀ i, LimitAt (x i).1 (T i)) :
    Paid F x (fun i => armed (x i)) T := by
  have a : Budget T := fun i => (z i).bound.one
  have b := Paid.input (F := F) (a := x) (T := T)
  have u := Fixed.var (F := F) (X := Cabinet F)
  have v := Fixed.var (F := F) (X := Cabinet F × ℕ)
  have l := (v.fst.snd.get v.snd).fst
  have r := u.fst.fst.fst.fst.fst.fst.payTab (.num 0)
    (.by_test (l.eq (.num 0)) v.fst.fst.fst.snd.snd.fst l) x a
    (fun i => (z i).bound.total)
  exact b.fst.fst.fst.pair (b.fst.fst.snd.fst.pair (b.fst.fst.snd.snd.fst.pair r))

theorem pay_shift {x : ι → Cabinet F} {z : ι → MapData F} {d : ι → ℕ}
    (v0 : ∀ i, LimitAt (x i).1 (T i)) (h : ∀ i, coherent (x i).1.1.1.1 (z i)) :
    Paid F (fun i => (x i,z i,d i)) (fun i => shiftAll (x i) (z i) (d i)) T := by
  let j := fun i => (x i,z i,d i)
  have a : Budget T := fun i => (v0 i).bound.one
  have u := Fixed.var (F := F) (X := Writing F)
  have w := Fixed.var (F := F) (X := (Writing F × ℕ) × Mem Bool)
  have l := fun i => (v0 i).bound.total
  have t := u.fst.fst.fst.fst.fst.fst.fst.payScan (Fixed.bit false).empty
    (w.snd.put (badMark_cost w.fst.fst.fst.fst.fst.fst.fst w.fst.fst.snd.fst w.fst.snd)
      (Fixed.bit true)) j a l
  let f := fun i => (j i,blocked (x i).1.1.1.1 (z i))
  have y := Fixed.var (F := F) (X := Writing F × Mem Bool)
  have v := Fixed.var (F := F) (X := (Writing F × Mem Bool) × ℕ)
  have b := y.fst.fst.fst.fst.fst.fst.fst.fst.payTab ((Fixed.bit false).pair blank_cost)
    (install_cost v.fst.snd v.fst.fst.fst.fst.fst.fst.fst v.fst.fst.snd.fst v.fst.fst.snd.snd v.snd
      (v.fst.fst.fst.snd.get v.snd)) f a l
  exact ((u.fst.fst.pair u.snd).paid j a |>.seq (pay_send v0 h)).pair ((Paid.input.pair t).seq b)

theorem pay_climb (x : ι → Cabinet F) (z : ∀ i, LimitAt (x i).1 (T i))
    (q : ∀ i, clean (x i).1.1.1.1)
    (p : ∀ i, Scan.Sound (litData (armed (x i)))) :
    Paid F x (fun i => climb (x i)) T := by
  have t := (pay_arm x z).seq (pay_travel _ (fun i => (z i).bound) q p)
  exact (Paid.input.pair t).seq (pay_shift z (fun i => aligned (armed (x i))))


end NR15.Loom
