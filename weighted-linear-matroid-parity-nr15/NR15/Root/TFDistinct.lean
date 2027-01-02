import NR15.Root.TFReserve

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.TF
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur NR15.Root.Loom NR15.Root.Seat

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V G : Finset I} {v : Seed F} {f g : I → F} {ρ : I → ℕ}
    {L M : List (Section I F)} {i j k : I} {a b m n d r q : ℕ}
    {A : Inventory F} {w : Label F} {x : Request F} {u : Kit F} {y : Package F}

local notation "sz" => Fintype.card I

variable {l : Section I F}
theorem axes_subset (v : OrderedParts K h n T L U) (m : l ∈ L) :
    l.axes ⊆ T := by
  induction v with
  | nil => simp at m
  | cons _ r _ _ _ _ ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact r
    exact (ih m).trans sdiff_subset

theorem section_pair (v : OrderedParts K h n T L U) {l' : Section I F}
    (m : l ∈ L) (q : l' ∈ L) (c : l ≠ l') : Disjoint l.axes l'.axes := by
  induction v with
  | nil => simp at m
  | cons _ _ _ _ _ u ih =>
    rcases List.mem_cons.mp m with p|p
    · rcases List.mem_cons.mp q with z|z
      · exact (c (p.trans z.symm)).elim
      rw [p]
      exact disjoint_sdiff.mono_right (axes_subset u z)
    rcases List.mem_cons.mp q with z|z
    · rw [z]
      exact (disjoint_sdiff.mono_right (axes_subset u p)).symm
    exact ih p z

theorem remote (v : OrderedParts K h n T L U)
    {b : Bool} (m : Seat.Ready e f L G b d) (a : .first S i g ∈ L) :
    Disjoint S G := by
  unfold Seat.Ready at m
  split at m
  next =>
    obtain ⟨j,_,_,w,_⟩ := m
    exact (section_pair v a w (by simp)).mono_right (subset_insert ..)
  rw [m]
  exact disjoint_empty_right _

theorem outside (G : Finset I) : (univ \ G).card = Loom.quota G := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Loom.quota]

theorem outside_dark (G : Finset I) (χ : I → Bool) :
    (dark χ (univ \ G)).card = darkQuota χ G := by
  rw [show dark χ (univ \ G) = dark χ univ \ dark χ G from by
    ext; simp only [dark,mem_filter,mem_sdiff]; tauto]
  rw [card_sdiff_of_subset (Partition.dark_le _ (subset_univ G)),darkQuota]

theorem initial_carries (G : Finset I) (χ : I → Bool) (d a : ℕ) :
    carries G χ d univ (vacant F a) := by
  rw [carries,outside,outside_dark]
  exact ⟨by change 0 + _ ≤ _; omega,by change 0 + _ ≤ _; omega⟩

end NR15.Root.TF
