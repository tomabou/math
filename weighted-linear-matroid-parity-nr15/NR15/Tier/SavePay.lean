import NR15.Tier.EditStage
import NR15.Tier.ResultCost
/-! Cost of the ordinary response assembly, after the solver returns
its sparse real flip lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR15.Tier.Stream SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

def expense (x : Hand F) := yard x + Builder.work (scene x) (2*pairs x)

theorem yard_le (x : Hand F) : yard x ≤ expense x :=
  le_add_of_nonneg_right ((Nat.cast_nonneg _).trans (Builder.width_bound _ _))

variable (x : I → Hand F) (y : I → Output)

theorem two_tab {S : Type} (z : S) (f : ℕ → S) :
    tab z 2 f = store (store (fun _ => z) 0 (f 0)) 1 (f 1) := by
  rw [← tab_succ z f 1,← tab_succ z f 0]
  rw [show tab z 0 f = fun _ => z from funext (fun _ => tab_out _ _ (Nat.zero_le _))]

theorem fixed_tiny {S : Type} : Fixed F (fun _ : S => tiny) := by
  have z : Fixed F (fun _ : S => ((0:ℕ),fun _ : ℕ => (0:ℕ))) :=
    (Fixed.num 0).pair (Fixed.num 0).empty
  simp only [tiny,two_tab]
  exact (Fixed.num 2).pair ((z.empty.put (Fixed.num 0) z).put (Fixed.num 1)
    ((Fixed.num 1).pair (Fixed.num 0).empty))

theorem paid_small (r : ∀ i, ValidList (x i) tiny) :
    Paid F x (fun i => smallSave (x i)) (fun i => yard (x i)) := by
  let b := yard_budget x
  have t := Paid.input.pair ((fixed_tiny (F:=F)).paid x b)
  have l := (t.seq (paid_records x (fun _ => tiny) r)).fst
  have q : Fixed F (fun _ : Hand F => seed (F:=F)) := by
    simp only [seed,blank,two_tab]
    have z := Fixed.num (F:=F) (X:=Hand F) 0
    have a := Fixed.num (F:=F) (X:=Hand F) 1
    have d := Fixed.num (F:=F) (X:=Hand F) 2
    have g := (Fixed.lit (F:=F) (X:=Hand F) 0).empty.empty
    exact ((((z.pair z.empty).pair (Fixed.int 0)).empty).pair (g.pair g)).pair
      ((z.pair (z.empty.pair z.empty)).pair ((d.pair ((z.empty.put z a).put a d)).pair
        (z.empty.pair z.empty)))
  exact (l.pair (q.paid x b).fst.snd).pair (q.paid x b).snd

variable (Z : ∀ i, Chart.Form F (pairs (x i))) (v : ∀ i, Profile (x i) (Z i) (y i))
  (r : ∀ i, ValidList (x i) (y i)) (d : ∀ i, changed (x i) ≤ rack (x i))
include v r d

theorem paid_save :
    Paid F (fun i => (x i,y i)) (fun i => save (x i) (y i)) (fun i => expense (x i)) := by
  let a := fun i => (x i,y i)
  let T := fun i => expense (x i)
  have l (i) := yard_le (x i)
  have w (i) := (r i).length
  have c (i) : (colors (x i) (y i)).1.1 ≤ 13*(rows (x i)+1) := (v i).valid.center_bound _
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have p := (paid_records x y r).mono l
  have u := z.fst.seq ((paid_scene x).mono l)
  have g := z.fst.seq ((paid_index x).mono l)
  have e (i) : Builder.work (scene (x i)) (y i).1 ≤ T i := by
    rw [w]
    exact le_add_of_nonneg_left (zero_le_one.trans (yard_ok _))
  have b := ((u.pair g).pair (z.snd.fst.pair p.snd)).seq ((Builder.paid_result
    (fun i => scene (x i)) (fun i => indices (x i)) (fun i => (y i).1)
    (fun i => records (x i) (y i)) (fun i => (v i).pos.pos)
    (fun i => (v i).valid) (fun i j k => (v i).short ⟨j,k⟩)).mono e)
  have t := b.fst.fst.fst
  have m := b.fst.snd
  have s := (z.fst.pair (z.snd.fst.pair (t.pair m))).seq ((paid_edit x y w d c).mono l)
  have q := (z.fst.pair (z.snd.fst.pair m)).seq ((paid_update x y w d c).mono l)
  exact (p.fst.pair (t.pair s)).pair ((z.fst.seq ((paid_changes x).mono l)).pair q)

end NR15.Tier.Deal
