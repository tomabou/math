import NR15.Tier.StudyEquality
/-! Greedy and supporting tests. The scalar rows, not vectors
in an enlarged dual space, are the objects of the walk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags

variable {F I J : Type} [Field F] [DecidableEq I] [Fintype I] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
theorem exposed {v : J → I → F} {key : J → ℤ} {j : J} :
    j ∈ greedy F v key ↔
      ∃ z : I → F, z ⬝ᵥ v j ≠ 0 ∧ ∀ i, key i < key j → z ⬝ᵥ v i = 0 := by
  constructor
  · intro h
    obtain ⟨d,m,n⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show v j ∉ before F v key j from h) inferInstance
    refine ⟨(dotProductEquiv F I).symm d,?_,?_⟩
    · rwa [← dotProductEquiv_apply_apply,LinearEquiv.apply_symm_apply]
    intro i l
    have q := Submodule.mem_map_of_mem (f:=d) (mem_before F v l)
    rwa [n,Submodule.mem_bot,← LinearEquiv.apply_symm_apply (dotProductEquiv F I) d,
      dotProductEquiv_apply_apply] at q
  rintro ⟨z,m,n⟩ l
  apply m
  have e : before F v key j ≤ LinearMap.ker (dotProductEquiv F I z) :=
    before_le (fun i w => n i w)
  exact e l

namespace Witness.Endpoint.Feedback
variable {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable (f : e.Feedback) {z : Fin b.n → F} {r : ℤ}

theorem prices :
    fees e.d.R e.d.P z r ↔ ∃ J, r = charge t x J ∧ read e.d.u z ⬝ᵥ f.trueCol J ≠ 0 := by
  constructor
  · rintro ⟨_,_,_,h,n⟩
    rw [← e.known.forgetful] at h
    obtain ⟨J,u⟩ := rejoin h
    obtain ⟨_,s⟩ := f.use J
    refine ⟨J,(u.priced e.known.account.price e.known.account.dis).2,?_⟩
    rwa [e.unique u s,f.actual] at n
  rintro ⟨J,rfl,g⟩
  obtain ⟨_,m⟩ := f.tagged J
  exact ⟨_,_,_,m,by rwa [f.actual]⟩

end Witness.Endpoint.Feedback
end NR15.Tier.Study
