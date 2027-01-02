import NR15.Tier.ArRender
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
local notation "fin" => Runs.tip D
local notation "stamp" => level n κ
local notation "markedAt" => Reel.flagged κ μ
local notation "wt" => lengthAt (Γ)
local notation "costOf" => beginAt (Γ)
local notation "price0" => localAt (Γ) P

variable {L : Layers}
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


/-- A coarse depth bound, used only for the geometry of the original
forest. All cost arguments below count the compressed groups. -/
theorem Given.coarse (h : Given n d N H Q κ D p₀ μ m) :
    Engine n d N (κ.1+H) Q κ μ m := by
  apply Spur.Given.engine
  have e := h.positive
  refine ⟨⟨by omega,h.rows,h.rank.trans (Nat.mul_le_mul (by omega) (by omega)),?_,
      h.cols,h.length⟩,h.bits,?_,h.witness⟩
  · exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (by omega))
  intro i
  exact (card_filter_le ..).trans ((card_range _).le.trans (Nat.le_add_right _ _))

namespace Layered
variable (z₀ : Layered κ D μ q L) (h : Given n d N H Q κ D p₀ μ m)
include z₀ h

theorem fee_step (u : k < L.1) (a : lo₀ k ≤ t) (b : t+1 ≤ hi₀ k) :
    costOf (t+1) = costOf t + wt t :=
  h.next_fee (b.trans_lt (z₀.bound h u))
    (z₀.intervals h u a (Nat.le_succ _) b).1

theorem mono_fee (u : k < L.1) (a : lo₀ k ≤ s) (b : s ≤ t) (c : t ≤ hi₀ k) :
    costOf s ≤ costOf t := by
  induction t,b using Nat.le_induction with
  | base => exact le_rfl
  | succ t d ih =>
    have p := h.span_pos (show t < κ.1 from
      (Nat.lt_of_succ_le c).trans (z₀.bound h u))
    rw [z₀.fee_step h u (a.trans d) c]
    exact (ih (by omega)).trans (le_add_of_nonneg_right p.le)

theorem span_pos (w : k < L.1) : 0 < slot k := by
  have x₀ := z₀.mono_fee h w le_rfl (z₀.nonempty _ w) le_rfl
  have y₀ := h.span_pos (z₀.bound h w)
  rw [span w]
  omega

theorem raw_link (w : Edge (Λ) k l) : Edge (Γ) (hi₀ k) (lo₀ l) := by
  obtain ⟨i,u,a,b,v,j⟩ := w
  change k < l at a
  change l < L.1 at b
  have f := a.trans b
  change i ∈ place k at u
  change i ∈ place l at v
  rw [mask f] at u
  rw [mask b] at v
  have p := z₀.bound h b
  have c := z₀.ordered h a b
  have e := z₀.nonempty l b
  have s : zone (hi₀ k) ⊆ zone (hi₀ l) := h.nested (c.le.trans e) p u v
  have r := z₀.intervals h b le_rfl e le_rfl
  have d₁ := (z₀.last f).2.2.2
  have d₂ := (z₀.first b).2.2.2
  have d₃ := (z₀.last b).2.2.2
  have q₀ := h.coarse.band_meets c (e.trans_lt p) s r.2
    (d₁.trans d₃.symm) (d₂.trans d₃.symm)
  refine ⟨i,u,c,e.trans_lt p,q₀ u,?_⟩
  intro t m₀ n₀ g
  have y₁ := h.nested (Nat.le_of_succ_le m₀) ((n₀.trans_le e).trans p) u g
  have y₂ := h.nested (n₀.le.trans e) p g v
  have y₃ : stamp t = q := le_antisymm
    ((level_mono y₂).trans_eq d₃) (d₁.symm.trans_le (level_mono y₁))
  obtain ⟨j',r',w'⟩ := (z₀.last f).2.2.1
  obtain ⟨o,b₀,r₀,f₀⟩ := z₀.covers h ((n₀.trans_le e).trans p) ⟨⟨j',y₁ r',w'⟩,y₃⟩
  have x₁ : k < o := by
    rcases lt_trichotomy k o with x|rfl|x
    · exact x
    · omega
    have := z₀.ordered h x f
    have := z₀.nonempty k f
    omega
  have x₂ : o < l := by
    rcases lt_trichotomy o l with x|rfl|x
    · exact x
    · omega
    have := z₀.ordered h x b₀
    have := z₀.nonempty l b
    omega
  apply j o x₁ x₂
  change i ∈ place o
  rw [mask b₀]
  exact (z₀.intervals h b₀ r₀ f₀ le_rfl).2 g

theorem advance (u : k < L.1) (a : lo₀ k ≤ t) (b : t+1 ≤ hi₀ k) :
    Edge (Γ) t (t+1) := by
  have r := b.trans_lt (z₀.bound h u)
  have j := (h.proper (Nat.lt_of_succ_lt r)).pivot
  exact ⟨_,j,le_rfl,r,(z₀.intervals h u a (Nat.le_succ _) b).2 j,fun _ e f => False.elim (by omega)⟩

theorem room : ∀ i, #((range L.1).filter fun k => Reel.flagged (φ) μ k ∧ i ∈ place k) ≤ H := by
  intro i
  refine le_trans ?_ (h.depth i)
  apply card_le_card_of_injOn (block L)
  · intro k w
    obtain ⟨e,_,y⟩ := mem_filter.mp w
    have k₀ := mem_range.mp e
    have a := z₀.source _ k₀
    obtain ⟨j,s,b⟩ := (z₀.last k₀).2.2.1
    have x := z₀.last k₀
    have t := h.inclusion a x.1 (show hi₀ k ≤ fin (src k) by
      exact Nat.le_sub_one_of_lt x.2.1) (h.blocks.next a).le
    rw [mask k₀] at y
    exact mem_filter.mpr ⟨mem_range.mpr a,⟨j,t s,b⟩,t y⟩
  intro k w l v e
  have p := mem_range.mp (mem_filter.mp w).1
  have r := mem_range.mp (mem_filter.mp v).1
  rcases lt_trichotomy k l with a|a|a
  · exact ((z₀.strict _ _ a r).ne e).elim
  · exact a
  exact ((z₀.strict _ _ a p).ne e.symm).elim

end Layered
end NR15.Hull

