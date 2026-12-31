import NR53.MirrorGroups
import NR53.WalkRank

/-! Regroupings are allowed only away from the unused coordinates.
Active parts are characterized without choosing representatives. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Wedge
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H} {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ}

variable {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {Z : Set I}

def working (R : Hubs D H) (Z : Set I) : Set H := {k | ∀ i ∈ Z, R.ofAxis i ≠ k}

structure Rigid (R : Hubs D H) (S : Hubs C G) (Z : Set I) : Prop where
  fixed : ∀ i ∈ Z, Wedge.home S i = Wedge.home R i
  cells : ∀ i ∈ Z, ∀ j, S.ofAxis j = S.ofAxis i ↔ R.ofAxis j = R.ofAxis i

omit [Fintype U] [Fintype V] in
theorem Rigid.symm (m : Rigid R S Z) : Rigid S R Z :=
  ⟨fun i e => (m.fixed i e).symm,fun i e j => (m.cells i e j).symm⟩

omit [Fintype U] [Fintype V] in
theorem Rigid.trans {W J : Type} {A : Family F I W} {T : Hubs A J}
    (m : Rigid R S Z) (u : Rigid S T Z) : Rigid R T Z :=
  ⟨fun i e => (u.fixed i e).trans (m.fixed i e),
    fun i e j => (u.cells i e j).trans (m.cells i e j)⟩

omit [Fintype U] [Fintype V] in
theorem Rigid.inverse (m : Rigid R S Z) {f : H → G} (e : ∀ i, f (R.ofAxis i) = S.ofAxis i) :
    f ⁻¹' working S Z = working R Z := by
  ext k
  change (∀ i ∈ Z, S.ofAxis i ≠ f k) ↔ ∀ i ∈ Z, R.ofAxis i ≠ k
  refine forall_congr' fun i => forall_congr' fun a => not_congr ?_
  have h := m.cells i a (R.hub k)
  rw [← e,R.own] at h
  exact eq_comm.trans (h.trans eq_comm)

namespace Guide
variable (g : Guide E)

def Keeps (_g : Guide E) (Z : Set I) := ∀ i ∈ Z, E.dark (R.ofAxis i)

end Guide
end NR53.Skew.Hubs
