import NR15.Tier.OACut
/-! The local and carried families describe every probe on a
selection meeting both sides of a cut. -/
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

namespace Cut
variable (p : Cut K h S T ι)
include p

theorem first (l : Later K (slice S c) T) (e : End S c (axis F i))
    (a : ∀ x ∈ slice S c, f ⬝ᵥ x = 0)
    (m : Live h S X) (y : Next h T Y) :
    Won (Realizes K h (S ∪ T) f) g (X ∪ Y) ↔
      Won (Realizes K h S c) g X ∧ Ends K h T f i Y := by
  rw [won_iff p.stars,and_iff_right (p.live m y)]
  rcases y with rfl|y
  · rw [union_empty,direct (flat_choice p.stars m.2.1 m.2.2) m.1 e a,
      ends_empty,won_iff p.stars,and_iff_right m]
  exact split_first p.stars l p.dis e a m y

theorem pair (u : UnitStar h i S) (m : j ∈ S) (n : j ≠ i) :
    Live h S {i,j} :=
  ⟨insert_subset u.mem (singleton_subset_iff.mpr m),
    NR15.Root.Path.one_choice u.1 ((u.2 _).mp m) n,⟨_,mem_insert_self ..⟩⟩

theorem second (u : UnitStar h i S) (l : Later K {axis F i} T)
    (a : f i = 0) (m : j ∈ S) (n : j ≠ i) (y : Next h T Y) :
    Won (Realizes K h (S ∪ T) f) g ({i,j} ∪ Y) ↔
      g ⬝ᵥ axis F i ≠ 0 ∧ Ends K h T f j Y := by
  have z := p.pair u m n
  have t := p.stars.inside i j (u.1.trans ((u.2 _).mp m).symm)
  rw [won_iff p.stars,and_iff_right (p.live z y)]
  rcases y with rfl|y
  · rw [union_empty,pair_hit p.stars.form t n.symm,ends_empty]
    simp [NR15.Root.Flag.det,a,mul_eq_zero]
  have b := flat_choice p.stars y.2.1 y.2.2
  rw [pair_through p.stars.form t n.symm
    (fun j m => by simpa using l _ (Set.mem_singleton _) j (y.1 m))
    (p.dis.mono z.1 y.1) (flat_choice p.stars z.2.1 z.2.2) b,
    later_factor b (by rwa [dot_axis]),ends_live p.stars y]

end Cut
end NR15.Tier.OA
