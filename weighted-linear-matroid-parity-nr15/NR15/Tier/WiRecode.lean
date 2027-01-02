import NR15.Tier.WiWalk
import NR15.Tier.SrPacking
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Watch
open NR53 NR53.Repair NR53.Phys Finset Front Wedge Skew Skew.Hubs
open NR53.Branched.Rescan.Period
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α a b : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
variable {V : Type} [Fintype V] {s i j : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
  {h g v : Pile F} {k l r : ℕ}

open NR53.Phys.Uncut NR15.Small.Screen.Archive
variable {c : Front.Data F}

theorem thin_start (h : Pile F) : Rise (thinPile h) h 0 :=
  ⟨le_rfl,le_of_eq (add_zero _).symm,fun _ y _ => ⟨y,fun _ _ => rfl⟩⟩

theorem canon_end (h : Pile F) : Rise h (canon c h) 0 := by
  have s : Save h (canon c h) h.2.1 := by
    refine ⟨le_rfl,?_⟩
    intro t w
    simp only [core,canon,tab_in _ _ w,fill]
  refine ⟨le_refl _,?_,fun k e _ => ⟨e,fun t u => s.cores t (u.trans_le e)⟩⟩
  rw [add_zero]
  apply le_of_eq
  change (((h.1 + bottom (canon c h) h.2.1):ℕ):ℤ) = ((h.1 + bottom h h.2.1:ℕ):ℤ)
  rw [s.level]

end NR15.Watch
