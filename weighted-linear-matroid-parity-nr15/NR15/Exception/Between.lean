import NR15.Exception.Source

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {Z J : Finset (Fin n)} {g : Fin n → Fin n} {bad : Finset ℕ}
local notation "Γ" => orderTag n κ

open NR53.Skew NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Hull NR15.Root.Slice NR15.Flag.RT
variable {χ : Fin n → Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {L : Layers} {η : Replace.Packet F} {P : Fin n → ℤ} {v x y : ℕ}
local notation "tip" => Old.pin n κ
local notation "zone" => Old.area n κ
local notation "lo₀" => start L
local notation "hi₀" => stop L
local notation "φ" => compact n κ L p₀
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "loc" => address n L p₀
local notation "Δ" => Old.delta n (compact n κ L p₀)


namespace Origin

variable (h : Raw n χ κ D p₀) (z : Partition D (Reel.flagged κ μ) L)
  (u₀ : Origin n κ μ L p₀ bad i k) (u₁ : Origin n κ μ L p₀ bad i l)
include h z u₀ u₁

theorem no_pivot (v₀ : (visits n (φ) i k).card = (visits n (φ) i l).card)
    (a : loc k i.val ≤ t) (b : t < loc l i.val) : tip t ≠ i := by
  intro r
  have xt := b.trans u₁.time
  have ob : Reel.flagged κ μ t := by
    obtain ⟨j,j₀,m⟩ := u₀.hit
    exact ⟨j,h.nested a xt u₀.inside (r ▸ (h.proper xt).pivot) j₀,m⟩
  obtain ⟨q,y,c,d⟩ := z.covers h xt ob
  have v : ax q = i :=
    (Hull.pivot y).trans (((z.intervals h y c d le_rfl).1).symm.trans r)
  have f : k ≤ q := by
    by_contra! w
    exact (z.ordered h w u₀.bound).not_ge (u₀.lo.trans (a.trans d))
  have g₀ : q < l := by
    rcases lt_trichotomy q l with p|p|p
    · exact p
    · exact (u₁.other (p ▸ v)).elim
    exact False.elim ((z.ordered h p y).not_ge (c.trans (b.le.trans u₁.hi)))
  exact (visit_lt f g₀ v).ne v₀

omit z in
theorem equal_marks (v₀ : (marks κ Z (loc k i.val)).card = (marks κ Z (loc l i.val)).card) :
    marks κ Z (loc k i.val) = marks κ Z (loc l i.val) := by
  have f (x y : ℕ) (a : x ≤ y) (q : y < κ.1) (e : i ∈ zone x) (w : i ∈ zone y) :
      marks κ Z x ⊆ marks κ Z y :=
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,h.nested a q e w (mem_filter.mp m).2⟩
  rcases le_total (loc k i.val) (loc l i.val) with a|a
  · exact eq_of_subset_of_card_le (f _ _ a u₁.time u₀.inside u₁.inside) v₀.ge
  exact (eq_of_subset_of_card_le (f _ _ a u₀.time u₁.inside u₀.inside) v₀.le).symm

theorem clock_equal (P : Fin n → ℤ) (r : j ∈ zone (loc k i.val)) (w : j ∈ zone (loc l i.val))
    (v₀ : (visits n (φ) i k).card = (visits n (φ) i l).card) :
    reading κ P i j (loc k i.val) = reading κ P i j (loc l i.val) := by
  rcases le_total (loc k i.val) (loc l i.val) with a|a
  · exact same_reading h P a u₁.time u₀.inside r (fun _ => no_pivot h z u₀ u₁ v₀)
  exact (same_reading h P a u₀.time u₁.inside w (fun _ => no_pivot h z u₁ u₀ v₀.symm)).symm

end Origin


end NR15.Exception
