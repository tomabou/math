import NR15.Flag.OrderedApply
import NR53.DrainAll

/-! Initialize a sheet at an actual, possibly reversed, leaf. The
distinguished unit is required even when all nonunit values vanish at
some later step. -/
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


open Submodule

def single (X : Type) (u v : X) : Option Unit → X := extra u (fun _ => v)

namespace Single
variable {j : Fin N} {G : Set (Fin N)} {d : L}
  (m : i ∈ G) (e : i ≠ j) (only : ∀ a ∈ G, a ≠ j → a = i)

local notation "VC" => single _ 0 (axis F i)
local notation "LC" => single _ ∅ (singleton d : Finset L)
local notation "RC" => single _ 0 (1 : ℕ)
local notation "Q₀" => Recover.ordinary F p s j G d
local notation "XC" => spoke F j (axis F i)

theorem reverse : basisElt F i * basisElt F j = - XC := gen_swap _ _

include e in
theorem independent : LinearIndependent F (code j none VC) := by
  have t : axis F i j = 0 := by simp [axis,Ne.symm e]
  have nz : XC ≠ 0 := by
    intro n
    have y := spoke_read j _ t
    rw [n,map_zero] at y
    have r := congrFun y i
    simp [axis] at r
  refine linearIndependent_option.mpr ⟨linearIndependent_unique_iff.mpr nz,?_⟩
  have u : span F (Set.range (code j none VC ∘ some)) ≤ LinearMap.ker vac.toLinearMap := by
    apply span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact vac_spoke _ _
  intro x
  have y : vac (1 : Channel F (Fin N)) = 0 := u x
  exact one_ne_zero ((map_one _).symm.trans y)

include m e only in
theorem leaf : Box Q₀ j none VC LC RC := by
  have cases' (B : Finset L) (x : Channel F (Fin N)) :
      applyAt Q₀ B x → (B = ∅ ∧ x = 1) ∨ (B = {d} ∧ x = - XC) := by
    rintro ⟨_,_,_,⟨rfl,_,_,_,rfl⟩|⟨rfl,a,b,g,_,_,rfl,rfl⟩⟩
    · exact .inl ⟨rfl,rfl⟩
    rw [only a b g]
    exact .inr ⟨rfl,reverse⟩
  refine ⟨⟨?_,?_,?_,?_⟩,independent e,?_,?_,?_,rfl,?_⟩
  · rintro (_|_)
    · exact ⟨1,0,0,1,.inl ⟨rfl,rfl,rfl,rfl,rfl⟩⟩
    exact ⟨_,_,_,_,.inr ⟨rfl,i,m,e,rfl,rfl,rfl,rfl⟩⟩
  · rintro (_|_) x u <;> rcases cases' _ _ u with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact ⟨1,one_ne_zero,by simp [code]⟩
    · simp [single,extra] at h
    · simp [single,extra] at h
    exact ⟨-1,neg_ne_zero.mpr one_ne_zero,by simp [code,single,extra]⟩
  · intro k B x u a
    rcases cases' _ _ u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp at a
    cases k
    · exact neg_mem (subset_span ⟨some (),Nat.zero_lt_one,rfl⟩)
    · simp [single,extra] at a
  · intro B x u
    rcases cases' _ _ u with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact subset_span ⟨none,rfl⟩
    exact neg_mem (subset_span ⟨some (),rfl⟩)
  · rintro (_|⟨⟩) (_|⟨⟩) <;> simp [single,extra]
  · rintro (_|⟨⟩) <;> simp [single,extra]
  · rintro (_|⟨⟩) <;> simp [single,extra]
  rintro (_|⟨⟩) <;> simp [single,extra,axis,Ne.symm e]

end Single
end NR15.Flag.Ordered
