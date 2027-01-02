import NR15.Tier.OAMono
import NR15.Tier.OddCapacity
/-! Any successful two-test label in a bipartite table uses
at most twice the number of black coordinates plus two. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open Module
variable {χ : I → Bool}

theorem white (b : Graded K χ Bool.not) (a : Hit K X f g) :
    #(X \ dark χ X) ≤ #(dark χ X) + 2 := by
  let t : ↥(X \ dark χ X) → I := Subtype.val
  let l := gather F t
  let r := Subtype.val (p:=fun i => i ∈ dark χ X)
  let u := ((lookup F r).comp K.mulVecLin).prod
    ((dotProductEquiv F I f).prod (dotProductEquiv F I g))
  have inj : Function.Injective (u.comp l) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro y z
    have p : (K *ᵥ l y) ∘ r = 0 := congrArg Prod.fst z
    have q : f ⬝ᵥ l y = 0 := congrArg Prod.fst (congrArg Prod.snd z)
    have v : g ⬝ᵥ l y = 0 := congrArg Prod.snd (congrArg Prod.snd z)
    have d : Rad K X (l y) := by
      refine ⟨fun j m => gather_miss ?_ y,?_⟩
      · rintro ⟨k,rfl⟩
        exact m (mem_sdiff.mp k.property).1
      intro j m
      by_cases w : j ∈ dark χ X
      · exact congrFun p ⟨j,w⟩
      change K j ⬝ᵥ gather F t y = 0
      have e : K j ∘ t = 0 := by
        funext k
        by_contra n
        have d := b j (t k) n
        have u : χ j ≠ true := fun h => w (mem_filter.mpr ⟨m,h⟩)
        exact (mem_sdiff.mp k.property).2
          (mem_filter.mpr ⟨(mem_sdiff.mp k.property).1,by
            change χ (t k) = true
            rw [d,Bool.eq_false_iff.mpr u];rfl⟩)
      rw [dot_gather,e,zero_dotProduct]
    have m := a _ d q v
    exact funext fun k => (gather_tag Subtype.val_injective y k).symm.trans (congrFun m _)
  simpa only [finrank_pi,finrank_prod,finrank_self,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem small (b : Graded K χ Bool.not) (a : Hit K X f g) (t : X ⊆ S) :
    #X ≤ 2 * #(dark χ S) + 2 := by
  have l := white b a
  have q : dark χ X ⊆ dark χ S := filter_subset_filter _ t
  have c := card_le_card q
  have u := card_sdiff_add_card_inter X (dark χ X)
  have m := card_le_card (inter_subset_right (s₁:=X) (s₂:=dark χ X))
  omega

end NR15.Tier.OA
