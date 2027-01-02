import NR15.Root.MdWindowed
import NR53.TieLabEconomyDirectory
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Root.Slice NR15.Root.Needles
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H a b : ℕ} [NeZero n]
  {κ : Replace.Packet F} {χ : Fin n → Bool}
  {v : Mem Bool} {D : Postorder.Split.Table} {p₀ : Mem ℕ}


set_option maxHeartbeats 700000 in
theorem short_directory
    (h : Raw n (Bands.colors n v) κ D p₀)
    (q : Bands.Compact n v κ)
    (u : Windowed (Bands.colors n v) κ D) :
    D.1 ≤ 23*(4*Fintype.card {i : Fin n // Bands.colors n v i = true}+2) := by
  let s := Bands.colors n v
  let f := fun j => symbolAt s v κ (Runs.tip D j)
  let A := (range D.1).image f
  let B := univ.filter fun i : Fin n => s i = true
  have m (x) (p : x ∈ A) : ∃ j, j < D.1 ∧ f j = x := by
    obtain ⟨j,r,w⟩ := mem_image.mp p
    exact ⟨j,mem_range.mp r,w⟩
  let e : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  choose j w b using fun i => m _ (e i).property
  have t : #A ≤ 4*B.card+2 := by
    apply code_count q (g:=s) (fun i => Runs.tip D (j i)) (fun i => h.blocks.room (w i))
    · intro i x p
      exact mem_filter.mpr ⟨mem_univ _,(Bands.in_rows.mp p).2⟩
    intro i k r
    change f (j i) = f (j k) at r
    exact e.injective (Subtype.ext ((b i).symm.trans (r.trans (b k))))
  let U := fun x => (range D.1).filter fun i => f i = x
  have small (x) (g : x ∈ A) : (U x).card ≤ 23 := by
    obtain ⟨l,z,r⟩ := m x g
    obtain ⟨i,a,d⟩ := (q.live (h.blocks.room z)).2
    have k : i ∈ x.1 := by rw [← r]; exact Bands.in_rows.mpr ⟨a,d⟩
    have y := u i x.1.card x.1.card
    rw [Nat.sub_self,Nat.mul_zero,Nat.zero_add] at y
    apply le_trans _ y
    apply card_le_card
    intro j w
    obtain ⟨h',t'⟩ := mem_filter.mp w
    have z' : Bands.rows s (Old.area n κ (Runs.tip D j)) = x.1 := congrArg Prod.fst t'
    exact mem_filter.mpr ⟨h',le_of_eq (congrArg card z'.symm),le_of_eq (congrArg card z'),
      (Bands.in_rows.mp (show i ∈ Bands.rows s (Old.area n κ (Runs.tip D j)) by rwa [z'])).1⟩
  have sub : range D.1 ⊆ A.biUnion U := by
    intro j z
    exact mem_biUnion.mpr ⟨f j,mem_image_of_mem _ z,mem_filter.mpr ⟨z,rfl⟩⟩
  have v₀ : B.card = Fintype.card {i : Fin n // Bands.colors n v i = true} :=
    (Fintype.card_subtype _).symm
  have y := ((card_le_card sub).trans card_biUnion_le).trans (sum_le_sum small)
  rw [card_range,sum_const,nsmul_eq_mul] at y
  rw [v₀] at t
  exact (show D.1 ≤ A.card*23 from y).trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left 23 t))

end NR15.Root.Solo.Relaunch

