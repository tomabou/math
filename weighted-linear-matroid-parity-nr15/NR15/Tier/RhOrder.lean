import NR15.Tier.RfBlocks
import NR15.Tier.RaLines
import NR15.Tier.SaMotion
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

local notation "slots₀" => selected κ y q t


open NR15.Filtered

def sectionMatrix (n : ℕ) [NeZero n] (κ : Replace.Packet F) (y : Schedule) (q t : ℕ) :=
  let s := selected κ y q t
  series (fun j => Reel.step n κ (s.2 j)) s.1

def stripMatrix (n : ℕ) [NeZero n] (κ : Replace.Packet F) (y : Schedule) (q : ℕ) :=
  series (sectionMatrix n κ y q) κ.1

theorem Labels.matrix (z : Labels n κ μ y) (q t) :
    chain (Reel.step n κ) (Member κ μ y q t) κ.1 = sectionMatrix n κ y q t := by
  let g := selected κ y q t
  refine reorder (R:=fun k l => l < g.1 ∧ g.2 l = k) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k b₀ a₀
    obtain ⟨j,e,h⟩ := z.covers (mem_piece.mpr ⟨b₀,a₀⟩)
    exact ⟨j,e,trivial,e,h⟩
  · intro l h _
    obtain ⟨b₀,a₀⟩ := mem_piece.mp (z.inside (show l < (selected κ y q t).1 from h))
    exact ⟨_,b₀,a₀,h,rfl⟩
  · rintro k l ⟨_,rfl⟩
    rfl
  · exact fun k l m h p => (enumerate_spec (matchesAt y q t) κ.1).inject _ h.1 _ p.1
      (h.2.trans p.2.symm)
  · exact fun _ _ _ h p => h.2.symm.trans p.2
  · intro k l i j h p b₀ a₀
    have w := increasing (κ:=κ) (y:=y) (q:=q) (t:=t) a₀ p.1
    change g.2 l < g.2 j at w
    rw [h.2,p.2] at w
    exact False.elim (b₀.not_ge w.le)

namespace Engine
variable (h : Engine n d N H Q κ μ m) (z : Labels n κ μ y)
include h z

theorem strip (q : ℕ) :
    chain (Reel.step n κ) (fun k => Reel.flagged κ μ k ∧ level n κ k = q) κ.1 =
      stripMatrix n κ y q := by
  rw [packets (g:=y.2) (n:=κ.1) (b:=fun _ a _ => z.lt _ a)]
  · have e : (fun t => chain (Reel.step n κ)
        (fun i => (Reel.flagged κ μ i ∧ level n κ i = q) ∧ y.2 i = t) κ.1) =
        sectionMatrix n κ y q := funext (z.matrix q)
    rw [e]
    rfl
  intro i j a b f g e
  have u := a.trans b
  rcases h.ordered.monotone _ _ a b with r|r
  · exact False.elim (e.ne (h.owner z a.le b (f.2.trans g.2.symm) r).symm)
  exact (h.ordered.localAt _ u).comm (h.ordered.localAt _ b) r.symm

theorem arranged :
    Shoal.charged κ μ = series (stripMatrix n κ y) (logFactor n + 1) := by
  change Reel.marked κ μ 0 κ.1 = _
  unfold Reel.marked
  simp only [Nat.zero_add]
  rw [packets (g:=level n κ) (n:=logFactor n+1) (b:=fun _ _ _ => level_lt)]
  · have e : (fun q => chain (Reel.step n κ)
        (fun i => Reel.flagged κ μ i ∧ level n κ i = q) κ.1) =
        stripMatrix n κ y := funext (h.strip z)
    rw [e]
    rfl
  intro i j a b _ _ e
  rcases h.ordered.monotone _ _ a b with r|r
  · exact False.elim (e.not_ge (level_mono r))
  exact (h.ordered.localAt _ (a.trans b)).comm (h.ordered.localAt _ b) r.symm

end Engine
end NR15.Spur

