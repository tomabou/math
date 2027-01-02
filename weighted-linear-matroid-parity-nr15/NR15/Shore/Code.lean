import NR15.Shore.Levels
import NR15.Pine.Tile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}


namespace Floors
variable (h : Floors f g cap d) (p : 0 < d)
include h

theorem echo (c : Coupled n f g k l) (e : ∀ i ∈ P k, count f i k + d ≤ cap i) :
    Pine.Echo n f g (P k) k l := by
  intro i m
  have eq := c.count _ m
  apply List.ext_getElem eq
  intro j h₀ h₁
  change j < count f i k at h₀
  let z := count f i k - (j+1)
  obtain ⟨a,b,v,y⟩ := selected (show z < count f i k by unfold z;omega)
  obtain ⟨u,r⟩ := h.link (b.trans c.left) v
    ((Nat.add_le_add_right (mono f i b.le) _).trans (e i m))
  have u₀ := (parallel r c (r.mem.mp v) (c.mem.mp m)).mp b
  have a₀ := up v b
  have a₁ := up (r.mem.mp v) u₀
  have b₀ := r.count _ v
  have j₀ : above f i k a = j := by unfold z at y;omega
  have j₁ : above g i l u = j := by omega
  have r₀ := at_level v b
  have r₁ := at_level (r.mem.mp v) u₀
  rw [j₀,List.getElem?_eq_getElem h₀] at r₀
  rw [j₁,List.getElem?_eq_getElem h₁] at r₁
  exact (Option.some.inj r₀).trans ((r.data i v).trans (Option.some.inj r₁).symm)

end Floors


end NR15.Root.High.Logbook
