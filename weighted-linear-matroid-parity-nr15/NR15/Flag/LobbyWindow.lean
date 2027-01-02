import NR15.Root.MdOutcomes
import NR15.Flag.LobbyPeer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby
open NR15.Root NR15.Root.Needles
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Postorder.Job F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}
theorem stayed [NeZero x.width] (w : Pages.OpenInput b₀ x []) :
    Weave.Shadow (Bands.colors x.width b₀) x.1 (Bands.colors x.width b₀) x.refreshed := by
  obtain ⟨π,G,e,_⟩ := w.licensed
  refine Weave.survey_shadow e rfl rfl ?_
  intro k g i t
  simp [onSide]

theorem in_window [NeZero x.width] {η : Fin x.width → Bool}
    (g : Pages.OpenInput b₀ x Z₀)
    (v : Weave.Shadow (Bands.colors x.width b₀) x.1 η x.refreshed) :
    Windowed η x.refreshed (Pages.update b₀ x).1 := by
  intro i a b
  have q := near_visits g (a-2) (b+2) i
  apply le_trans _ (q.trans (by omega))
  have r := once_plan g
  have j := (NR53.Postorder.Split.Pages.outline g.compact).proper
  let m := NR53.Postorder.Split.Pages.build b₀ x
  have h (k : ℕ) (e : k < (Pages.update b₀ x).1.1) :
      Runs.tip (Pages.update b₀ x).1 k = finalPos m k := by
    have u : pt (Pages.update b₀ x).1 (k+1) = finalPos m k + 1 := final_next j r e
    rw [Runs.tip,u,Nat.add_sub_cancel]
  apply card_le_card_of_injOn (Runs.tip (Pages.update b₀ x).1)
  · intro k t
    obtain ⟨e,l,p,w⟩ := mem_filter.mp t
    have y := mem_range.mp e
    have z := (Pages.Compressed.survey_blocks g).room y
    have s := v.2 _ z
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr z,z,?_,k,y,(h _ y).symm⟩,?_,dark_count (n:=x.width) s p⟩
    · show i ∈ Old.area x.width x.1 (Runs.tip (Pages.update b₀ x).1 k)
      erw [s.area]
      exact w
    have e := dark_count (n:=x.width) s.symm le_rfl
    exact Nat.sub_le_iff_le_add.mpr (l.trans e)
  intro k t l u eq
  have q := Pages.Compressed.survey_blocks g
  rcases lt_trichotomy k l with y|y|y
  · have w := mem_range.mp (mem_filter.mp u).1
    exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq).elim
  · exact y
  have w := mem_range.mp (mem_filter.mp t).1
  exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq.symm).elim

theorem sparse_rows [NeZero x.width] {η : Fin x.width → Bool}
    (g : Pages.OpenInput b₀ x Z₀)
    (v : Weave.Shadow (Bands.colors x.width b₀) x.1 η x.refreshed) :
    Nearby η x.refreshed (Pages.update b₀ x).1 := by
  intro i a
  have q := short_visits g (a+2) i
  apply le_trans _ (q.trans (le_of_eq (by omega)))
  have r := once_plan g
  have b := (NR53.Postorder.Split.Pages.outline g.compact).proper
  let m := NR53.Postorder.Split.Pages.build b₀ x
  have h (k : ℕ) (e : k < (Pages.update b₀ x).1.1) :
      Runs.tip (Pages.update b₀ x).1 k = finalPos m k := by
    have u : pt (Pages.update b₀ x).1 (k+1) = finalPos m k + 1 := final_next b r e
    rw [Runs.tip,u,Nat.add_sub_cancel]
  apply card_le_card_of_injOn (Runs.tip (Pages.update b₀ x).1)
  · intro k t
    obtain ⟨e,l,w⟩ := mem_filter.mp t
    have y := mem_range.mp e
    have z := (Pages.Compressed.survey_blocks g).room y
    have s := v.2 _ z
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr z,z,?_,k,y,(h _ y).symm⟩,dark_count (n:=x.width) s l⟩
    show i ∈ Old.area x.width x.1 (Runs.tip (Pages.update b₀ x).1 k)
    erw [s.area]
    exact w
  intro k t l u eq
  have q := Pages.Compressed.survey_blocks g
  rcases lt_trichotomy k l with y|y|y
  · have w := mem_range.mp (mem_filter.mp u).1
    exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq).elim
  · exact y
  have w := mem_range.mp (mem_filter.mp t).1
  exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq.symm).elim

end NR15.Flag.Lobby
