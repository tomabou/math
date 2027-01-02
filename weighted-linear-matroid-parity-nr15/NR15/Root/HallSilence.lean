import NR15.Root.HallStream

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hall
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {v : ℕ → I → F} {Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q X Z : Finset I} {i j k : ℕ} {l m r : I} {α β : Bool}
    {x y g f : I → F} {h : I → I} {ρ : I → ℕ}
    {L M N : Flag.Sequence I F} 

variable {o : Role I F} {e : ℕ → Role I F}
open Role

variable {E J D H : Finset ℕ}

variable {W : ℕ → Finset I} {f₀ : ℕ → I → F}
variable (u : Channel K h S V H e J Y f₀) (z : Casts K h J Y f₀ W)

include u z

theorem Channel.dry (p : x ∈ streams K h J Y f₀ W) :
    ∀ l ∈ pending J W, (K *ᵥ x) l = 0 := by
  obtain ⟨i,m,a,_,d⟩ := p
  intro l q
  obtain ⟨j,n,t⟩ := mem_biUnion.mp q
  by_cases w : j = i
  · exact d _ (w ▸ t)
  have y := u.face _ n _ m w _ _ (u.unseen z n (on_axis t)) ((u.post _ m).ambient a)
  rwa [Hollow.link,axis_dot] at y

theorem Channel.silent (r₀ : Raw K h ρ S U R V e)
    (g : Light R V (logical K e (incoming e)) H)
    (p : x ∈ streams K h J Y f₀ W) :
    ∀ l ∈ litAxes V H e ∪ U, (K *ᵥ x) l = 0 := by
  obtain ⟨i,m,a,_⟩ := p
  exact on_lit r₀ g (fun _ v => u.prior _ m _ v _ ((u.post _ m).ambient a))
    (fun _ t => u.flow _ t _ m _ a)

theorem Channel.avoid : Disjoint S (cleared J Y W) := by
  rw [cleared,disjoint_biUnion_right]
  exact fun _ m => (u.distinct _ m).mono_right sdiff_subset

theorem Channel.combine (r₀ : Raw K h ρ S U R V e)
    (g : Light R V (logical K e (incoming e)) H) :
    Covered K h (S \ litAxes V H e ∪ cleared J Y W)
      (resident e V (S \ litAxes V H e) ∪ streams K h J Y f₀ W) := by
    have s := less_closed r₀.yard.all (r₀.closed H).2
    have o := (r₀.broom g).squares
    exact o.union (u.cover z (Subset.refl J)) r₀.yard.form s (u.still z (Subset.refl J))
      ((u.avoid z).mono_left sdiff_subset) (by
        rintro x v y ⟨i,m,d,_⟩
        exact u.prior _ m _ (resident_mono sdiff_subset v) _ ((u.post _ m).ambient d))
      Set.subset_union_left Set.subset_union_right

theorem Channel.keep (r₀ : Raw K h ρ S U R V e)
    (g : Light R V (logical K e (incoming e)) H)
    (x₀ : x ∈ resident e V (S \ litAxes V H e) ∪ streams K h J Y f₀ W)
    (m : l ∈ litAxes V H e ∪ U ∪ pending J W) : (K *ᵥ x) l = 0 := by
  rcases mem_union.mp m with y|y
  · rcases x₀ with p|p
    · exact (r₀.broom g).silent _ p _ y
    exact u.silent z r₀ g p _ y
  rcases x₀ with p|p
  · exact u.hidden z (resident_mono sdiff_subset p) _ y
  exact u.dry z p _ y

end NR15.Root.Hall
