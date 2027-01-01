import FastLDMI.Blocking.Pipe.Close

/-! The sets of old representatives can be counted directly.
No row of a consumed provisional class is charged twice. -/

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


omit [Fintype I]

theorem cluster_empty : cluster T φ ∅ = ∅ := by simp [cluster]

theorem cluster_union : cluster T φ (U ∪ V) =
    cluster T φ U ∪ cluster T φ V := by
  ext i
  simp only [mem_union,in_cluster,image_union]
  tauto

theorem cluster_insert : cluster T φ (insert i U) =
    fiber T φ i ∪ cluster T φ U := by
  ext j
  simp only [mem_union,in_cluster,in_fiber,image_insert,mem_insert]
  tauto

theorem cluster_full : Full T φ (cluster T φ U) :=
  ⟨cluster_sub,fun _ t _ k => in_cluster.mpr ⟨(in_fiber.mp k).1,by
    rw [(in_fiber.mp k).2];exact (in_cluster.mp t).2⟩⟩

theorem Full.absorb (a : Full T φ U) (d : Disjoint V U) (v : V ⊆ T) :
    Disjoint (cluster T φ V) U := by
  apply disjoint_left.mpr
  intro i m n
  obtain ⟨j,t,e⟩ := mem_image.mp (in_cluster.mp m).2
  exact disjoint_left.mp d t (a.2 _ n (in_fiber.mpr ⟨v t,e⟩))

theorem Full.color_zero (a : Full T φ U) (d : Disjoint V U) (v : V ⊆ T) :
    Disjoint (V.image φ) (U.image φ) := by
  apply disjoint_left.mpr
  intro i m n
  obtain ⟨j,t,rfl⟩ := mem_image.mp m
  obtain ⟨k,l,e⟩ := mem_image.mp n
  exact disjoint_left.mp d t (a.2 _ l (in_fiber.mpr ⟨v t,e.symm⟩))

theorem Full.fixed (g : Scheme T H φ B) (a : Full T φ U) (m : i ∈ U) : φ i ∈ U :=
  a.2 _ m (g.root (a.1 m)).1

theorem Minimal.fixed (g : Scheme T H φ B) (a : Full T φ U)
    (m : Minimal U i) : φ i = i :=
  le_antisymm (g.roots _ (a.1 m.1)).2.2 (m.2 _ (a.fixed g m.1))

theorem Minimal.whole (g : Scheme T H φ B) (a : Full T φ U)
    (m : Minimal U i) (q : i ∈ H) : U ⊆ H :=
  fun _ t => g.final _ q _ (a.1 t) (m.2 _ t)

theorem pin_minimal (v : i ∈ U) : Minimal U (pin U i) := by
  rw [pin,dif_pos ⟨_,v⟩]
  exact ⟨min'_mem _ _,fun _ q => min'_le _ _ q⟩

end
end FastLDMI.Blocking.Route.Pipe
