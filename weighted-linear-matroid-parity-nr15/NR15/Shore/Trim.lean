import NR15.Shore.Levels
import NR15.Root.HiPost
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
variable (h : Floors f g cap d) (p₀ : 0 < d)
include h p₀

theorem alone (t : Thick n f) (w : Distinct n f)
    (z : i ∈ Q l) (p : count g i l + (d+1) ≤ cap i) :
    Alone n g l := by
  obtain ⟨k,c⟩ := h.inverse z (by omega) p₀
  have m := c.mem.mpr z
  refine ⟨c.area ▸ t k c.left,?_⟩
  intro b _ e a₀ b₀
  have z' : i ∈ Q b := a₀.symm ▸ z
  have v := mono g i e
  rw [succ z] at v
  obtain ⟨a,y⟩ := h.inverse z' (by omega) p₀
  have eq : P a = P k := y.area.trans (a₀.trans c.area.symm)
  have q := w a y.left k c.left eq ((y.pin (eq.symm ▸ m)).trans (b₀.trans (c.pin m).symm))
  subst a
  exact unique z' z ((y.count i m).symm.trans (c.count i m))

theorem erase (t : Thick n f) (w : Distinct n f) (r : Reduce.Peel.Trace n g f')
    (y : Pine.Shape n f') : Floors f f' cap (d+1) := by
  refine ⟨h.left,y,h.fits,h.uniform,?_⟩
  intro k z i m b
  obtain ⟨l,c⟩ := h.link z m (by omega)
  have s := c.mem.mp m
  rw [c.count _ m] at b
  obtain ⟨a,v⟩ := trail r c.right (h.alone p₀ t w s b)
    (fun _ q _ e u => h.alone p₀ t w u ((Nat.add_le_add_right (mono _ _ e.le) _).trans
      (h.constant p₀ s (Nat.le_succ d) b q)))
  exact ⟨a,c.trans v⟩

theorem no_tiny (t : Thick n f) (z : d ≤ cap i) (e : l < V) (y : i ∈ Q l) :
    ¬ Tiny (Q l) := by
  obtain ⟨k,s,m,eq⟩ := selected (show 0 < count f i U by have := h.fits i;omega)
  obtain ⟨b,r⟩ := h.link s m (by omega)
  have m₁ := r.mem.mp m
  have a : b ≤ l := le_of_not_gt fun a => by
    have := (earlier y m₁).mpr a
    have := r.count i m
    omega
  have v : Q b ⊆ Q l := h.right.nested a e m₁ y
  exact fun w => t k s (tiny_sub (r.area.symm ▸ v) ⟨i,m⟩ w)

end Floors

end NR15.Root.High.Logbook
