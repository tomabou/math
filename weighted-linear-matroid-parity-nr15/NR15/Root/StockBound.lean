import NR15.Root.StockNext

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

theorem next_size :
    (next o a b Z).card = (changes a b).card * 2 + Z.card := by
  rw [next,Binary.packet,card_image_of_injective _ step_injective,card_univ]
  simp only [Binary.Labels,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]

theorem black_size (g : Graded K χ Bool.not) (r : Nonsingular K Q) :
    (dark χ Q).card * 2 = Q.card := by
  obtain ⟨e,_,_⟩ := Binary.arrange (g.sub Subtype.val) (nonsingular_iff.mp r)
  have h := Fintype.card_congr e
  rw [Fintype.card_sum,Fintype.card_coe,← two_mul,mul_comm] at h
  rw [← Partition.dark_cast]
  rw [← h]
  simp [Spine.dark,here,Fintype.card_subtype]
  congr 1

theorem world_stock_subset (g : Slots.First rank o) (v : U ⊆ W) :
    world rank o a (W \ U) ⊆
      (world rank o o W \ used o a U) ∪ (changes o a).image (plug I a) := by
  intro x u
  have w : Slots.Weak rank o a := fun i =>
    or_iff_not_imp_left.mpr (fun m => g i _ (Ne.symm m))
  have n : x ∉ used o a U := fun p => disjoint_left.mp
    (stock_off g w (disjoint_left.mpr (fun _ t y => (mem_sdiff.mp y).2 t))) p (world_sub u)
  rw [in_world] at u
  rcases x with (((k|i)|⟨i,y⟩)|⟨i,y⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨in_world.mpr (mem_sdiff.mp u).1,n⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨in_world.mpr (show o i = o i from rfl),n⟩)
  · exact mem_union_left _ (mem_sdiff.mpr
      ⟨in_world.mpr (lt_of_le_of_lt (rank_le w i) u),n⟩)
  exact mem_union_right _ (mem_image.mpr
    ⟨i,mem_changes.mpr u.1,by simp [plug,show y = a i from u.2]⟩)

theorem world_black (g : Slots.First rank o) (v : U ⊆ W)
    (reg : Nonsingular (augmented M) (used o a U))
    (z : Graded (augmented M) χ Bool.not) :
    (dark χ (world rank o a (W \ U))).card ≤ (dark χ (world rank o o W)).card := by
  have w : Slots.Weak rank o a := fun i =>
    or_iff_not_imp_left.mpr (fun m => g i _ (Ne.symm m))
  have d : dark χ (used o a U) ⊆ dark χ (world rank o o W) :=
    Partition.dark_le χ (in_next w v)
  have h := black_size z reg
  rw [used,next_size] at h
  have p : dark χ (world rank o a (W \ U)) ⊆
      (dark χ (world rank o o W) \ dark χ (used o a U)) ∪
      (changes o a).image (plug I a) := by
    intro x s
    obtain ⟨r,t⟩ := mem_filter.mp s
    rcases mem_union.mp (world_stock_subset g v r) with y|y
    · obtain ⟨f,b⟩ := mem_sdiff.mp y
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨f,t⟩,
        fun e => b (mem_filter.mp e).1⟩)
    exact mem_union_right _ y
  refine (card_le_card p).trans ((card_union_le ..).trans ?_)
  rw [card_sdiff_of_subset d]
  apply le_trans (Nat.add_le_add_left card_image_le _)
  unfold used at d ⊢
  have u := card_le_card d
  omega

end NR15.Root.Board
