import NR15.Tier.StudyLocal
import NR15.Tier.Positive

/-! The seed of a signed perturbation is exact in the original
coordinates of the reduced chart. This includes cells with
more pairs than rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
open NR15.Tier.Wire.Reader (run Computed Source)
variable {F : Type} [Field F] [DecidableEq F] {x : Hand F} {n : ℕ}
  {X : Cabinet F} {ρ : Fin n → Fin n} {j : Fin n} {f : Axis x ↪ Fin n}
  {C Y : Matrix (Fin n) (Fin n) F} {u W : Fin n → Fin n → F}

theorem Site.quotient (a : Site x X ρ j f)
    (s : Source X ρ C u) (b : Computed X ρ C u Y W)
    (y : Wire.Reader.Shelved X ρ C) :
    Chart.Quotient (Sector.array (data x)).a (selected x) (Y.submatrix f f) := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,l⟩ := y
  obtain ⟨d,q,h⟩ := a.wires c
  have m := Sector.interior q c.valid (A:=chart x) (J:=selected x) (w:=weight x)
    s.tones a.side (fun i k r => (a.paired i k).mpr (Prod.mk.inj r).1)
    (fun i k => (a.paired i k).mp) a.fees
    (fun B => by rw [l]; exact a.regular b c.valid.cover B)
  obtain ⟨e,k⟩ := (order x).lines
  have p (i : Axis x) : axes x (number x i).val = (f i).val := by
    rw [axes,tab_in _ _ (number x i).isLt,a.address]
  have z := Sector.reads c q (m:=(lines x,axes x)) (a:=number x) s.model.clean p h m
  have t : Deal.file x = Print.file X := a.view.file
  unfold Sector.array Sector.format data
  dsimp only
  rw [t]
  have eq := z.matrix k (order x)
  have w := Chart.from_book m (Wire.Reader.graph c s b q) e
  rw [← eq] at w
  exact w

end NR15.Tier.Deal
