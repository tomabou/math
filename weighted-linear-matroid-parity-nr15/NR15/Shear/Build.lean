import NR15.Shear.Output
import NR15.Shear.Sort
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

open NR15.Run
theorem pay_emit (z : ι → End F) :
    Paid F z (fun i => emit (z i)) (fun i => area (size (z i).1.1.1) (cols (z i).1.1.1)) := by
  have h := (Fixed.var (F:=F) (X:=End F)).fst.fst.fst.fst.fst
  have g : Fixed F (fun x : (End F × ℕ) × ℕ => get x.1.1 x.1.2 x.2) := by circuit
  exact h.fst.payRect h.snd g z (fun _ => area_one _ _) (fun _ => area_ok _ _)

theorem pay_batch (z : ι → Layout F) :
    Paid F z (fun i => batch (z i)) (fun i => area (size (z i).1.1) (len (z i).1.1)) := by
  let t := fun i => area (size (z i).1.1) (len (z i).1.1)
  have b : Budget t := fun _ => area_one _ _
  have h := (Fixed.var (F:=F) (X:=Layout F)).fst.fst.fst
  have f : Fixed F (fun x : (Layout F × ℕ) × ℕ => flag x.1.1 x.1.2 x.2) := by circuit
  have g : Fixed F (fun x : (Layout F × ℕ) × ℕ => entry x.1.1 x.1.2 x.2) := by circuit
  have k := h.snd.fst.grid h.fst.fst (.bit false) f z b fun i => by
    have v := area_ok (size (z i).1.1) (len (z i).1.1)
    exact ⟨v.2.1,v.1,(mul_comm ..).le.trans v.2.2⟩
  have w := h.fst.fst.payRect h.snd.fst g z b fun _ => area_ok _ _
  have r := Paid.input (F:=F) (a:=z) (T:=t)
  have a := r.fst.fst.fst
  exact (a.fst.pair (a.snd.snd.pair a.snd.fst)).pair (k.pair (w.pair r.snd.snd))


end NR15.Shear
