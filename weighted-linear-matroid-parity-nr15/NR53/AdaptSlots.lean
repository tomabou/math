import NR53.PackResult

/-! The inverse permutation used by the paid terminal call has the same size as the unconsumed unit mask. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Finset Substitute.Pool
variable {F : Type} [Field F] [DecidableEq F]

theorem units_in {a : Command F} {z : Recovery.Region} {h : ℕ}
    {E : Mat F a.2.2.1.1 a.2.1.1.2} {w : Fin a.2.1.1.2 → ℤ} {P : Prices a.2.2.1.1 h}
    (u : Sound.{1} a z E w P) :
    (dispatch a).1.s = (chosen a.2.2.1.1 a.2.2.1.2.1.2).card := by
  obtain ⟨U,H,_,D,R,S,j,b,π,σ,A,Q,c,B,show₀,price,row,pr,asgn,hf,hb⟩ := u
  obtain ⟨q,hq,hz⟩ := j.assignment asgn a.1.2.2.1
  have r := Fintype.card_congr (q.trans (dispatch a).1.numbering)
  rw [Fintype.card_fin,Fintype.card_coe] at r
  exact r.symm

end NR53.Packing
