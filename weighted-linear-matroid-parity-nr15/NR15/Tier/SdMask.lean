import NR15.Tier.ScFrame
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spur
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ

variable {y : Schedule}

variable {e : Bool} {X Y : Grid F}
open NR53.Skew NR15.Handoff

variable {s : Ids} {w : Mem ℤ}
local notation "χ₀" => frame κ w s H a b e X
local notation "iAt" => cursor s e


def cover (κ : Replace.Packet F) (a t : ℕ) :=
  tab false a fun i => decide (i = 0) || places κ t i

def directory (κ : Replace.Packet F) (a t : ℕ) :=
  Compact.build (cover κ a t) a

theorem covers (h : i.val < a) (r₀ : i ∈ Old.area n κ t) :
    Compact.mask (directory κ a t) i.val := by
  change cover κ a t i.val = true
  rw [cover,tab_in _ _ h]
  exact Bool.or_eq_true _ _ |>.mpr (Or.inr r₀)

theorem kept_size (h : a ≤ n) (t : ℕ) (κ : Replace.Packet F) :
    Compact.count (directory κ a t) ≤ size n κ t + 1 := by
  have f := Compact.built (cover κ a t) a
  rw [directory,f.size]
  let u := (range a).filter fun i => cover κ a t i
  have b₀ : u ⊆ insert 0 ((region n κ t).image Fin.val) := by
    intro i e
    obtain ⟨v₁,w⟩ := mem_filter.mp e
    have b := mem_range.mp v₁
    rw [cover,tab_in _ _ b,Bool.or_eq_true,decide_eq_true_eq] at w
    rcases w with w|w
    · exact mem_insert.mpr (Or.inl w)
    exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨i,b.trans_le h⟩,mem_region.mpr w,rfl⟩))
  exact (card_le_card b₀).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right card_image_le _))

namespace Panel
variable (p : Panel n d a κ s)
include p

theorem orientation (r : Rope (Γ) s.2 s.1 w) :
    Oriented (Γ) s.2 w (χ₀) e (axisAt n) := by
  refine ⟨p.regular,r,fun _ b => band_at _ b,?_,?_⟩
  · intro k b₀ i a₀ h
    have j : i < a := a₀
    change point κ (iAt k) = (axisAt n i).val at h
    rw [axisAt_eq (j.trans_le p.rows)] at h
    rw [seat _ b₀,anchor,h,ite_eq_left (decide_eq_true j)]
  intro k b₀ i a₀ h
  have j : i < a := a₀
  obtain ⟨v₀,f⟩ := p.access e (k:=k) b₀
  apply f.active (i:=axisAt n i) (e:=e) v₀
  rw [axisAt_eq (j.trans_le p.rows)]
  rw [value _ _ j b₀] at h
  exact h

theorem closed (z : ∀ j < s.1, Old.area n κ (s.2 j) ⊆ Old.area n κ t) :
    Compact.Closed (directory κ a t) (χ₀) := by
  have r := Compact.built (cover κ a t) a
  refine ⟨r,?_,?_⟩
  · have g : cover κ a t 0 := by rw [cover,tab_in _ _ p.live];rfl
    exact Nat.zero_lt_of_lt (r.right 0 p.live g).1
  intro k b₀ i a₀ h
  have r₁ : k < s.1 := b₀
  have j : i < a := a₀
  let u : Fin n := ⟨i,j.trans_le p.rows⟩
  obtain ⟨v₁,h₁,w₁⟩ := p.centered (i:=u) r₁ j h
  have f := (p.access e r₁).2
  have l := z _ (Height.pos_lt e r₁)
  have v₂ := covers (i:=u) j (l (f.inside _ w₁))
  rw [h₁]
  exact ⟨v₂,covers v₁ (l f.pivot)⟩

end Panel
end NR15.Spur

