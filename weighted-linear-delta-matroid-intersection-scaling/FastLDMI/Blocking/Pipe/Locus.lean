import FastLDMI.Blocking.Pipe.Unwind

/-! Local geometry for the speculative suffix pass. Its colors are
provisional. Only the index order and membership are tested here. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}


def Full (T : Finset I) (φ : I → I) (U : Finset I) :=
  U ⊆ T ∧ ∀ i ∈ U, fiber T φ i ⊆ U

structure Scheme (T H : Finset I) (φ : I → I) (B : I → I → K) : Prop where
  later : H ⊆ T
  roots : ∀ i ∈ T, φ i ∈ T ∧ φ (φ i) = φ i ∧ φ i ≤ i
  upper : Tri B
  suffix : ∀ i ∈ T, i ∉ H → Blank H (B i)
  final : ∀ i ∈ H, ∀ j ∈ T, i ≤ j → j ∈ H

def Minimal (s : Finset I) (i : I) :=
  i ∈ s ∧ ∀ j ∈ s, i ≤ j

def BeforeAll (H : Finset I) (x : I → K) (U : Finset I) :=
  ∀ i ∈ H, x i ≠ 0 → ∀ j ∈ U, i < j

omit [Fintype I]

theorem fiber_full (T : Finset I) (φ : I → I) (i : I) :
    Full T φ (fiber T φ i) :=
  ⟨filter_subset _ _,fun _ v => subset_of_eq (fiber_same (in_fiber.mp v).2)⟩

theorem Full.empty : Full T φ ∅ := ⟨empty_subset _,by simp⟩

theorem Full.union (a : Full T φ U) (b : Full T φ V) : Full T φ (U ∪ V) :=
  ⟨union_subset a.1 b.1,fun i v => (mem_union.mp v).elim
    (fun k => (a.2 i k).trans subset_union_left)
    (fun k => (b.2 i k).trans subset_union_right)⟩

theorem Full.fresh (a : Full T φ U) (m : i ∈ T) (n : i ∉ U) :
    Disjoint (fiber T φ i) U := by
  apply disjoint_left.mpr
  intro j k v
  exact n (a.2 _ v (in_fiber.mpr ⟨m,(in_fiber.mp k).2.symm⟩))

theorem Full.sub (a : Full T φ U) (b : V ⊆ U) :
    cluster T φ V ⊆ U := by
  rw [cluster_eq]
  exact biUnion_subset.mpr fun j n => a.2 _ (b n)

theorem Scheme.root (a : Scheme T H φ B) (m : i ∈ T) :
    Minimal (fiber T φ i) (φ i) := by
  obtain ⟨r,f,_⟩ := a.roots _ m
  exact ⟨in_fiber.mpr ⟨r,f⟩,fun j v => by
    rw [←(in_fiber.mp v).2];exact (a.roots _ (in_fiber.mp v).1).2.2⟩

theorem Minimal.pin (a : Minimal U i) (m : j ∈ U) : Pipe.pin U j = i :=
  le_antisymm (by rw [Pipe.pin,dif_pos ⟨_,m⟩];exact min'_le _ _ a.1) (a.2 _ (at_pin m))

theorem Minimal.join (a : Minimal U i) (b : Minimal V j) :
    Minimal (U ∪ V) (min i j) := by
  constructor
  · rcases le_total i j with z|z
    · rw [min_eq_left z];exact mem_union_left _ a.1
    rw [min_eq_right z];exact mem_union_right _ b.1
  exact fun _ m => (mem_union.mp m).elim
    (fun v => (min_le_left ..).trans (a.2 _ v)) (fun v => (min_le_right ..).trans (b.2 _ v))

end
end FastLDMI.Blocking.Route.Pipe
