import NR15.Flag.TideAtom
/-! A trial price row is a linear form on the original vector
space. Its address values are constructed only on the local cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}





open Pale
variable {a : Alt A} {Y Y' : Publication F N L} {E E' : Pullback F N}



namespace Tide
variable (e : Tide x A τ f pay s Y a E 0)
    (w : Level.Sound N x) {b : ℤ} {Z : Fin N → F}


include e in
theorem dual (g : ℕ) (ξ : Dual F (Fin N → F)) :
    ∃ φ : Dual F (Fin N → F), ∀ v, φ (E g v) = ξ v := by
  let bound := ∑ i : Fin N, Level.depth x i.val
  induction g using WellFounded.induction (measure (fun g => bound-g)).wf generalizing ξ with
  | h g ih =>
    by_cases u : ∃ i : Fin N, g < Level.depth x i.val
    · obtain ⟨U,H,tU,D,R,p,h₀,P,T,z,q,r,k,_⟩ := e.step _ (Nat.zero_le _) u
      obtain ⟨i,l⟩ := u
      have stop : Level.depth x i.val ≤ bound :=
        single_le_sum (f:=fun i : Fin N => Level.depth x i.val) (fun _ _ => Nat.zero_le _) (mem_univ i)
      have y : (measure (fun g => bound-g)).rel (g+1) g := by
        change bound-(g+1) < bound-g
        omega
      obtain ⟨φ,c⟩ := ih _ y (ξ.comp z.L)
      exact ⟨φ, fun v => by rw [k,LinearMap.comp_apply,c,LinearMap.comp_apply,(Shadow.reverse z).1 _]⟩
    push Not at u
    refine ⟨ξ,fun v => ?_⟩
    rw [← Hubs.columns v,map_sum]
    simp only [map_smul,fun i => e.stop g (Nat.zero_le _) i (u i)]

end Tide
end NR15.Flag.Ordered
