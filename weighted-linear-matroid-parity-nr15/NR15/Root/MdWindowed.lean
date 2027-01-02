import NR15.Root.MdNearby
import NR15.Root.MdWindowVisits
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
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
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}
def Windowed (χ : Fin n → Bool) (κ : Replace.Packet F) (D : Postorder.Split.Table) :=
  ∀ i : Fin n, ∀ a b : ℕ, #((range D.1).filter fun t =>
    a ≤ (Bands.rows χ (Old.area n κ (Runs.tip D t))).card ∧
      (Bands.rows χ (Old.area n κ (Runs.tip D t))).card ≤ b ∧ i ∈ Old.area n κ (Runs.tip D t))
      ≤ 4*(b-a)+23

theorem windowed [NeZero x.width] {η : Fin x.width → Bool}
    (g : Wave.Eligible x V₀ d Z₀)
    (v : Weave.Shadow (Bands.colors x.width x.board.2.1) x.job.1 η x.job.refreshed) :
    Windowed η x.job.refreshed x.notes := by
  intro i a b
  have q := near_visits g.valid (a-2) (b+2) i
  apply le_trans _ (q.trans (by omega))
  have r := once_plan g.valid
  have j := (NR53.Postorder.Split.Pages.outline g.valid.compact).proper
  let m := NR53.Postorder.Split.Pages.build x.board.2.1 x.job
  have h (k : ℕ) (e : k < x.notes.1) :
      Runs.tip x.notes k = finalPos m k := by
    have u : pt x.notes (k+1) = finalPos m k + 1 := final_next j r e
    rw [Runs.tip,u,Nat.add_sub_cancel]
  apply card_le_card_of_injOn (Runs.tip x.notes)
  · intro k t
    obtain ⟨e,l,p,w⟩ := mem_filter.mp t
    have y := mem_range.mp e
    have z := (Pages.Compressed.survey_blocks g.valid).room y
    have s := v.2 _ z
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr z,z,?_,k,y,(h _ y).symm⟩,?_,dark_count (n:=x.width) s p⟩
    · show i ∈ Old.area x.width x.job.1 (Runs.tip x.notes k)
      erw [s.area]
      exact w
    have e := dark_count (n:=x.width) s.symm le_rfl
    exact Nat.sub_le_iff_le_add.mpr (l.trans e)
  intro k t l u eq
  have q := Pages.Compressed.survey_blocks g.valid
  rcases lt_trichotomy k l with y|y|y
  · have w := mem_range.mp (mem_filter.mp u).1
    exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq).elim
  · exact y
  have w := mem_range.mp (mem_filter.mp t).1
  exact ((lt_of_lt_of_le (q.ordered y w) (q.lower w)).ne eq.symm).elim

variable {η : Fin n → Bool} {ν : Replace.Packet F}

theorem Windowed.same (h : Windowed χ κ D)
    (e : ∀ k < D.1, Old.area n κ (Runs.tip D k) = Old.area n ν (Runs.tip D k)) :
    Windowed χ ν D := by
  intro i a b
  apply le_trans _ (h i a b)
  apply card_le_card
  intro k w
  obtain ⟨u,g⟩ := mem_filter.mp w
  exact mem_filter.mpr ⟨u,by rw [e _ (mem_range.mp u)];exact g⟩

omit [NeZero n] in
theorem dark_mass (n N H a : ℕ) (b : Mem Bool) (L : Set (Fin n)) :
    Cut.mass (sort N H a) (Bands.colors n b) L =
      (Bands.rows (Bands.colors n b) L).card * N + (∑ i : Fin n, if i ∈ L then 1 else 0) * (H*H) := by
  unfold Bands.colors
  rw [mass_eq]
  have z : (∑ i : Fin n, if b i.val = true ∧ i ∈ L then 1 else 0) =
      #(Bands.rows (fun i : Fin n => b i.val) L) := by simp [Bands.rows,and_comm]
  rw [z]

omit [NeZero n] in
theorem dark_gap {A₀ B₀ : Set (Fin n)} (d : A₀ ⊆ B₀)
    (v : big (sort N H a) (Bands.colors n b₀) A₀)
    (u : ¬big (sort N H b) (Bands.colors n b₀) B₀) (e : 0 < N) :
    #(Bands.rows (Bands.colors n b₀) B₀) ≤ #(Bands.rows (Bands.colors n b₀) A₀) + (b-a) := by
  obtain ⟨t,i,h,r⟩ := v
  have p := le_of_not_gt (fun g => u ⟨g,i,d h,r⟩)
  rw [dark_mass] at t p
  change N*a < _ at t
  change _ ≤ N*b at p
  have y : (∑ i : Fin n, if i ∈ A₀ then 1 else (0:ℕ)) ≤
      (∑ i : Fin n, if i ∈ B₀ then 1 else (0:ℕ)) := by
    apply sum_le_sum
    intro i _
    by_cases q : i ∈ A₀
    · simp [q,d q]
    simp [q]
  have z := Nat.mul_le_mul_right (H*H) y
  apply Nat.le_of_mul_le_mul_right _ e
  rw [Nat.add_mul]
  have g := Nat.mul_le_mul_right N (show b ≤ a + (b-a) by omega)
  rw [Nat.add_mul,mul_comm b,mul_comm a] at g
  omega

end NR15.Root.Needles
