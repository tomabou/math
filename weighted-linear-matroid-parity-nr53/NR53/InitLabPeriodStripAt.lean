import NR53.InitLabPeriodStripPay

/-! On a real pair the entire pile remains unchanged. On a virtual class all members omit the same synthetic bottom marker. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}

namespace Stock

theorem strip_at (h : c.1.1.1 = n) (i : Fin n) :
    piles n (c.strip x₀) i = clipped i.val (c.virtual i.val) (piles n x₀ i) :=
  tab_in _ _ (i.isLt.trans_eq h.symm)

theorem strip_real (h : c.1.1.1 = n) (e : c.virtual i.val ≠ true) :
    piles n (c.strip x₀) i = piles n x₀ i := by
  rw [strip_at h,clipped,ite_eq_right e]

theorem strip_leaf (h : c.1.1.1 = n) (e : c.virtual i.val ≠ true) :
    leafPrice n (c.strip x₀) i = leafPrice n x₀ i := by
  rw [leafPrice,startPrices,strip_real h e]
  rfl

theorem strip_depth (h : c.1.1.1 = n)
    (t : ∀ i, TrueDepth (piles n x₀ i)) (i : Fin n) :
    TrueDepth (piles n (c.strip x₀) i) := by
  rw [strip_at h]
  exact clip_depth i.val _ (t i)

theorem strip_sums (h : c.1.1.1 = n)
    (t : ∀ i, Pile.Sums i.val (piles n x₀ i)) (i : Fin n) :
    Pile.Sums i.val (piles n (c.strip x₀) i) := by
  rw [strip_at h]
  exact clip_sums _ _ (t i)

theorem strip_encodes (h : c.1.1.1 = n)
    (cfg : Casts w c t₁ π s)
    (pins : ∀ i ∈ L, savedName (piles n x₀ i) j.val 0 = (w.root i).val) :
    EncodedBy c (piles n x₀) j L (piles n (c.strip x₀)) := by
  intro i y
  rw [strip_at h,clippedAt,bottomFlag,pins _ y,← cfg.marks i]
  exact Pile.Same.refl _

end Stock

end NR53.Branched.Rescan.Period
