import NR53.ProjectNormalize
import NR53.PinPolicy
import NR53.DelayedSealed

/-! An edge corresponds to a nonzero second term. A component is either entirely in, or entirely outside, the support of a full row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Strand
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
variable {V : Type} [DecidableEq V] {b : I → V} {a : I}

def Edge (L : Posted F I) (i j : I) := L.used i ∧ i ≠ j ∧ L.v i j ≠ 0
def Endpoint (L : Posted F I) (i : I) := ∃ j, Edge L i j ∨ Edge L j i

structure Partition (L : Posted F I) (b : I → V) : Prop where
  along : ∀ {i j : I}, Edge L i j → b i = b j
  exacts : ∀ p : I → Prop, (∀ i j, Edge L i j → (p i ↔ p j)) →
    ∀ i j, b i = b j → (p i ↔ p j)

theorem Partition.endpoints (g : Partition L b) (e : b i = b j) :
    Endpoint L i ↔ Endpoint L j :=
  g.exacts (Endpoint L) (fun i j h => iff_of_true ⟨j,.inl h⟩ ⟨i,.inr h⟩) i j e

theorem Edge.wide (h : Edge L i j) (s : Ledger E M L) : (M (R.ofAxis i)).wide := by
  by_contra q
  have a := h.2.2
  rw [s.narrow i h.1 q] at a
  exact a (by simp [axis,h.2.1.symm])

theorem Endpoint.wide (h : Endpoint L i) (s : Ledger E M L) : (M (R.ofAxis i)).wide := by
  obtain ⟨j,h|h⟩ := h
  · exact h.wide s
  rw [s.inner _ h.1 _ h.2.2]
  exact h.wide s

theorem Edge.same (h : Edge L i j) (s : Ledger E M L) (sp : Guide.Sparse L)
    (d : E.full k) : E.row k i ≠ 0 ↔ E.row k j ≠ 0 := by
  obtain ⟨u,c,p,r⟩ := sp _ h.1
  have e : j = u := by
    by_contra z
    exact h.2.2 (by simp [r,axis,z,h.2.1.symm])
  subst u
  have l : c ≠ 0 := by
    intro a
    exact h.2.2 (by simp [r,axis,a,h.2.1.symm])
  have v := ((E.span _).mp (s.space _ h.1)).1 k d
  rw [r,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,sub_eq_zero] at v
  simp [v,l]

theorem Partition.room (g : Partition L b) (s : Ledger E M L) (e : b i = b j) :
    M (R.ofAxis i) = M (R.ofAxis j) := by
  refine (g.exacts (fun k => M (R.ofAxis i) = M (R.ofAxis k)) ?_ _ _ e).mp rfl
  exact fun i j l => by rw [s.inner _ l.1 _ l.2.2]

/-! Completeness forces each nonzero component to have a free vertex. Fullness then identifies that vertex with the old pivot. -/
def free (L : Posted F I) (b : I → V) (i : I) := ∃ j, b i = b j ∧ ¬L.used j

theorem Partition.find_free (g : Partition L b) (s : Ledger E M L)
    (h : E.full k) (r : E.row k i ≠ 0) : free L b i := by
  by_contra z
  have l : L.Orth (slice b (b i) (E.row k)) := by
    intro j u
    rw [slice_dot]
    have d : slice b (b i) (L.v j) = if b j = b i then L.v j else 0 := by
      ext a
      by_cases t : L.v j a = 0
      · simp [slice,t,ite_apply]
      have p : b j = b a := by
        by_cases q : j = a
        · rw [q]
        exact g.along ⟨u,q,t⟩
      simp only [slice,p,ite_apply,Pi.zero_apply]
      split_ifs <;> rfl
    rw [d]
    split
    · exact ((E.span _).mp (s.space _ u)).1 _ h
    exact dotProduct_zero _
  have q := s.basis _ l (fun j a => ite_eq_right (fun p => z ⟨j,p.symm,a⟩))
  exact r (by simpa [slice] using congrFun q i)

theorem Partition.pivot (g : Partition L b) (s : Sealed E M L)
    (e : b i = b j) (t : ¬L.used j) (h : (M (R.ofAxis i)).wide) :
    j = (M (R.ofAxis i)).pin := by
  by_contra l
  apply t
  apply s.all
  rw [permits,← g.room s.toLedger e,ite_eq_left h]
  exact ⟨s.board.touched _ h,l⟩

/-! The component that contains the passive vertex is exactly the support of the row. Other incident components are entirely active. -/
section

theorem Partition.locate (g : Partition L b) (s : Sealed E M L)
    (h : (M k).wide) (r : E.row k j ≠ 0) (e : M (R.ofAxis j) = M k) :
    b j = b (M k).pin := by
  have f := s.board.large _ h
  obtain ⟨u,a,w⟩ := g.find_free s.toLedger f r
  have y := g.pivot s a w (by rwa [e])
  rw [e] at y
  exact y ▸ a

variable [Fintype H]

theorem Partition.classify (g : Partition L b) (s : Sealed E M L) (v : E.Visible)
    (sp : Guide.Sparse L) (h : Endpoint L i) (u : free L b i) :
    b i = b j ↔ E.row (R.ofAxis i) j ≠ 0 := by
  have a := h.wide s.toLedger
  have d := s.board.large _ a
  let z := s.guide v
  have p : ∀ j, E.row (R.ofAxis i) j ≠ 0 →
      M (R.ofAxis j) = M (R.ofAxis i) := by
    intro j m
    have q : z.point j = z.point i := z.group.mpr (E.eqv.symm (E.atom m))
    exact s.board.eq (congrArg R.ofAxis q)
  obtain ⟨k,l,r⟩ := u
  have k' : k = (M (R.ofAxis i)).pin := g.pivot s l r a
  subst k
  constructor
  · intro t
    have u := g.exacts (fun a => E.row (R.ofAxis i) a ≠ 0)
      (fun _ _ f => f.same s.toLedger sp d) _ _ (l.symm.trans t)
    exact u.mp (z.atPin d)
  · exact fun m => l.trans (g.locate s a m (p j m)).symm

theorem Partition.must_free (g : Partition L b) (s : Sealed E M L)
    (h : Endpoint L i) (t : E.row (R.ofAxis i) i ≠ 0) :
    free L b i :=
  g.find_free s.toLedger (s.board.large _ (h.wide s.toLedger)) t

end

end NR53.Skew.Hubs.Strand
