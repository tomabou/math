import FastLDMI.Blocking.Pipe.Palette

/-! Merging a reported mask. Its closure is computed using one
scan to mark the affected roots and one scan to collect their fibers. -/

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


def cluster (T : Finset I) (φ : I → I) (U : Finset I) :=
  T.filter (fun i => φ i ∈ U.image φ)

def pin (M : Finset I) (i : I) :=
  if h : M.Nonempty then M.min' h else i

def repaint (M : Finset I) (φ : I → I) (i : I) :=
  if i ∈ M then pin M i else φ i

omit [Fintype I]

theorem in_cluster : i ∈ cluster T φ U ↔ i ∈ T ∧ φ i ∈ U.image φ := mem_filter

theorem cluster_sub : cluster T φ U ⊆ T := filter_subset _ _

theorem clustered (t : U ⊆ T) : U ⊆ cluster T φ U :=
  fun _ m => in_cluster.mpr ⟨t m,mem_image_of_mem _ m⟩

theorem cluster_eq : cluster T φ U = U.biUnion (fiber T φ) := by
  ext i
  rw [in_cluster,mem_biUnion,mem_image]
  exact ⟨fun ⟨a,j,b,t⟩ => ⟨j,b,in_fiber.mpr ⟨a,t.symm⟩⟩,
    fun ⟨j,b,t⟩ => ⟨(in_fiber.mp t).1,j,b,(in_fiber.mp t).2.symm⟩⟩

theorem at_pin (n : i ∈ M) : pin M i ∈ M := by
  rw [pin,dif_pos ⟨i,n⟩]
  exact min'_mem _ _

theorem pin_le (n : i ∈ M) : pin M i ≤ i := by
  rw [pin,dif_pos ⟨i,n⟩]
  exact min'_le _ _ n

theorem repaint_at (n : i ∈ M) : repaint M φ i ∈ M := by
  rw [repaint,if_pos n]
  exact at_pin n

theorem repaint_le (n : i ∈ M) : repaint M φ i ≤ i := by
  rw [repaint,if_pos n]
  exact pin_le n

theorem repaint_eq (n : i ∈ M) (m : j ∈ M) : repaint M φ i = repaint M φ j := by
  rw [repaint,repaint,if_pos n,if_pos m,pin,pin,dif_pos ⟨i,n⟩,dif_pos ⟨i,n⟩]

theorem Palette.out (a : Palette A S L φ) (n : i ∈ L \ S)
    (m : i ∉ cluster (L \ S) φ U) :
    repaint (cluster (L \ S) φ U) φ i ∉ cluster (L \ S) φ U := by
  rw [repaint,if_neg m]
  intro q
  exact m (in_cluster.mpr ⟨n,(a.fixed n) ▸ (in_cluster.mp q).2⟩)

end
end FastLDMI.Blocking.Route.Pipe
