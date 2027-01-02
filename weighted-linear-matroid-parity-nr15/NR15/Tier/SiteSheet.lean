import NR15.Tier.SiteWires
/-! Restriction of the global computed form to one top component. -/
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

abbrev weight (x : Hand F) : Fin (pairs x) → ℤ := (input x).weight

structure Priced (x : Hand F) : Prop where
  sheet : NR53.Sheet (chart x) (weight x) (selected x) (Sector.array (data x)).a (Sector.array (data x)).d
  size : (slots x).1 ≤ 4*rows x+3

def Priced.prepare (q : Priced x) (p : 0 < rows x) : Sector.Prepared F :=
  ⟨data x,p,q.sheet,q.size⟩

namespace Site
variable (a : Site x X ρ j f)
include a

theorem regular (b : Computed X ρ C u Y W)
    (l : ∀ i k, ρ i = ρ k → currentPin n X i = currentPin n X k)
    (B : Selection (pairs x)) :
    NonsingularOn (Sector.inside (currentPin n X) C) (f '' exchanged (selected x) B) ↔
      CompletePairs (chart x) B := by
  obtain ⟨e,k⟩ := (order x).lines
  rw [Wire.image_regular,Wire.internal f a.member,← Wire.image_regular C,
    b.bases _ (a.sat l B),Wire.image_regular]
  exact (a.standard b e k).tests B

theorem ready (s : Source X ρ C u) (b : Computed X ρ C u Y W)
    (y : Wire.Reader.Shelved X ρ C) : Priced x := by
  obtain ⟨E,V,_,_,_,T,D,g,M,c,l⟩ := y
  obtain ⟨d,q,h⟩ := a.wires c
  have m := Sector.interior q c.valid (A:=chart x) (J:=selected x) (w:=weight x)
    s.tones a.side (fun i k r => (a.paired i k).mpr (Prod.mk.inj r).1)
    (fun i k => (a.paired i k).mp) a.fees
    (fun B => by rw [l]; exact a.regular b c.valid.cover B)
  obtain ⟨e,k⟩ := (order x).lines
  have u (i : Axis x) : axes x (number x i).val = (f i).val := by
    rw [axes,tab_in _ _ (number x i).isLt,a.address]
  refine ⟨?_,a.wire_bound c⟩
  have z := Sector.sheet c q (m:=(lines x,axes x)) (a:=number x) s.model.clean u h m
    (order x) (a.standard b e k).valid
  have t : Deal.file x = Print.file X := a.view.file
  unfold Sector.array Sector.format data
  dsimp only
  rw [t]
  exact z

end Site
end NR15.Tier.Deal
