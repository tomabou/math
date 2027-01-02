import NR15.Tier.Safe

/-! Local interface for a table of actual threshold representatives.
The empty choice occupies a separate slot and is never a column. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Finset Submodule
variable {F I C L H : Type} [Field F] [DecidableEq I]
  {j : I} {v : C → I → F} {label : C → Finset L}
  {Q : Tagged F I L} {J : Finset L} {x y : Channel F I}

def spoke (F : Type) [Field F] (j : I) : (I → F) →ₗ[F] Channel F I :=
  (LinearMap.mulLeft F (basisElt F j)).comp (gen F)

theorem spoke_read (j : I) (u : I → F) (e : u j = 0) :
    response (coord F j) (spoke F j u) = u := by
  change response _ (gen F (axis F j) * gen F u) = _
  rw [response_pair,show coord F j (axis F j) = 1 by simp [coord,axis],
    show coord F j u = 0 from e,one_smul,zero_smul,sub_zero]

theorem vac_spoke (j : I) (u : I → F) : vac (spoke F j u) = 0 := by
  change vac (gen F (axis F j) * gen F u) = _
  rw [map_mul,vac_gen,zero_mul]

theorem spoke_eq (j : I) (e : focus j y = y) (z : vac y = 0) :
    spoke F j (response (coord F j) y) = y := by
  rw [focus_def,z,zero_smul,zero_add] at e
  exact e

def labelCost (label : C → Finset L) (i : C) := ((label i).card:ℤ)

structure Book (Q : Tagged F I L) (j : I) (v : C → I → F) (label : C → Finset L) :
    Prop where
  nonempty : ∀ i, label i ≠ ∅
  cert : ∀ i, ∃ t : F, t ≠ 0 ∧ ∃ w b x, Q (label i) w b x (t • spoke F j (v i))
  free : ∀ i, v i j = 0
  lin : LinearIndependent F v
  dominates : ∀ {J w b x y}, Q J w b x y →
    response (coord F j) y ∈ above F v (labelCost label) J.card

namespace Book
variable (g : Book Q j v label)
include g

theorem strong : LinearIndependent F (spoke F j ∘ v) := by
  have e : response (coord F j) ∘ (spoke F j ∘ v) = v :=
    funext fun i => spoke_read _ _ (g.free i)
  exact LinearIndependent.of_comp (response (coord F j)) (by rw [e];exact g.lin)

theorem spoke_above {J : Finset L} {w b : ℤ} (q : Q J w b x y)
    (z : vac y = 0) (e : focus j y = y) :
    y ∈ above F (spoke F j ∘ v) (labelCost label) J.card := by
  rw [← above_map]
  exact ⟨_,g.dominates q,spoke_eq _ e z⟩

theorem region {owner : L → H} {k : H}
    (placed : ∀ {J w b x y}, Q J w b x y → ∀ l ∈ J, owner l = k)
    (i : C) (l : L) (m : l ∈ label i) : owner l = k := by
  obtain ⟨_,_,_,_,_,q⟩ := g.cert i
  exact placed q l m

end Book

def unpack (label : C → Finset L) : Option C → Finset L
  | none => ∅
  | some i => label i

def vectors (v : C → I → F) : Option C → I → F
  | none => 0
  | some i => v i

end NR15.Tier.Tree
