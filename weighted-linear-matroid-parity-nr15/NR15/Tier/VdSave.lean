import NR15.Tier.VcTree
import NR15.Tier.SavePay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal.Mini
open NR53 NR15.Tier.Stream SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
variable (x : I → Hand F) (y : I → Output)
variable (Z : ∀ i, Chart.Form F (pairs (x i))) (v : ∀ i, Profile (x i) (Z i) (y i))
  (r : ∀ i, ValidList (x i) (y i)) (d : ∀ i, changed (x i) ≤ rack (x i))
include v r d

theorem pay_save :
    Paid F (fun i => (light (x i),y i)) (fun i => save (x i) (y i)) (fun i => expense (x i)) := by
  let a := fun i => (light (x i),y i)
  let x₁ := fun i => light (x i)
  have r₁ (i) : ValidList (x₁ i) (y i) := ⟨(r i).length,(r i).sparse⟩
  let T := fun i => expense (x i)
  have l (i) := yard_le (x i)
  have w (i) := (r i).length
  have c (i) : (colors (x i) (y i)).1.1 ≤ 13*(rows (x i)+1) := (v i).valid.center_bound _
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have p := (paid_records x₁ y r₁).mono l
  have u := z.fst.seq ((paid_scene x₁).mono l)
  have g := z.fst.seq ((paid_index x₁).mono l)
  have e (i) : Builder.work (scene (x i)) (y i).1 ≤ T i := by
    rw [w]
    exact le_add_of_nonneg_left (zero_le_one.trans (yard_ok _))
  have b := ((u.pair g).pair (z.snd.fst.pair p.snd)).seq ((Builder.paid_result
    (fun i => scene (x i)) (fun i => indices (x i)) (fun i => (y i).1)
    (fun i => records (x i) (y i)) (fun i => (v i).pos.pos)
    (fun i => (v i).valid) (fun i j k => (v i).short ⟨j,k⟩)).mono e)
  have t := b.fst.fst.fst
  have m := b.fst.snd
  have s := (z.fst.pair (z.snd.fst.pair (t.pair m))).seq ((paid_edit x₁ y w d c).mono l)
  have q := (z.fst.pair (z.snd.fst.pair m)).seq ((paid_update x₁ y w d c).mono l)
  exact (p.fst.pair (t.pair s)).pair ((z.fst.seq ((paid_changes x₁).mono l)).pair q)


end NR15.Tier.Deal.Mini
