import NR15.Arch.Limits

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Arch

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix NR15.Contact
open NR53.Repair NR53.Repair.Actual.Forest
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l d : ℕ}
  {A C V U : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {Z Y : Set (Fin n)} 
  {e : Fin m ↪ Fin n} {s : Fin n → Bool}

open NR15.Flag
variable {ι : Type*} {δ : ℝ}

theorem paid (x : ι → Flip.Request F) (R : ι → Grid F × Grid F) (a : ι → Move F)
    (h g : ι → ℕ) (p : 0 < δ) (q : ∀ i, Limits (x i) (a i) (h i) (g i)) :
    Paid F (fun i => (x i,R i,a i)) (fun i => run (x i) (R i) (a i))
      (fun i => Panel.fee δ (h i) (g i) (x i).1.1) := by
  let T := fun i => Panel.fee δ (h i) (g i) (x i).1.1
  have t : Budget T := fun i => (Nat.one_le_cast.mpr (q i).size).trans ((q i).length p)
  have u : Paid F (fun i => (x i,R i,a i)) (fun i => swap (x i) (R i)) T :=
    (Paid.input.fst.fst.fst.pair (Paid.input.fst.fst.snd.fst.pair
      Paid.input.snd.fst.fst)).pair Paid.input.fst.snd
  have w : Paid F (fun i => (x i,R i,a i)) (fun i => (Flip.run (swap (x i) (R i)),a i)) T :=
    (u.seq (Panel.paid_flip p _ h g (fun i => (q i).pos) (fun i => (q i).size)
      (fun i => (q i).enough) (fun i => (q i).tall) (fun i => (q i).flips))).pair Paid.input.snd.snd
  have v := Fixed.var (F:=F) (X:=Parcel F)
  apply w.seq
  refine (v.snd.fst.snd.payRect v.snd.fst.fst fixed_point _ t
    (fun i => (q i).entry p)).pair (v.snd.fst.fst.payRect v.snd.fst.snd fixed_mirror _ t ?_)
  intro i
  obtain ⟨l,r,u⟩ := (q i).entry p
  exact ⟨r,l,by rw [mul_comm];exact u⟩


end NR15.Arch
