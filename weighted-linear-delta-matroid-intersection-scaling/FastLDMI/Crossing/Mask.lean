import FastLDMI.Crossing.Frame

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}

variable {A : Finset (Fin k)} {u v : Site k V}

/-- Deleting whole subtrees on the expanded alternating matrix. -/
def linked (s : Fin k → Event V K) (A : Finset (Fin k)) (u v : Site k V) :=
  Pf.same (A.image (side s)) (inl u) (inl v)

theorem linked_iff :
    linked s A u v ↔ ∀ a ∈ A, (inl u ∈ side s a ↔ inl v ∈ side s a) := by
  constructor
  · intro h a p; exact h _ (mem_image_of_mem _ p)
  intro h z hz; obtain ⟨a,p,rfl⟩ := mem_image.mp hz
  exact h a p

theorem eq_link (u v : V) :
    linked s A (inr u) (inr v) ↔ Pf.same (A.image fun a => (s a).scope) u v := by
  rw [linked_iff]
  change (∀ a ∈ A, (leaf u ∈ side s a ↔ leaf v ∈ side s a)) ↔ _
  simp only [leaf_side]
  constructor
  · intro h z hz; obtain ⟨a,p,rfl⟩ := mem_image.mp hz; exact h _ p
  intro h a p; exact h _ (mem_image_of_mem _ p)

theorem lo_link {a : Index k V} :
    Pf.same (A.image (side s)) (low a) (inl v) ↔ linked s A (inl a) v := by
  rw [linked_iff]
  constructor
  · intro h j p
    have q := h _ (mem_image_of_mem _ p)
    rw [upper_side] at q
    exact q
  intro h z hz
  obtain ⟨j,p,rfl⟩ := mem_image.mp hz
  rw [upper_side]
  exact h _ p

open scoped Classical

def maskedRow (s : Fin k → Event V K) (A : Finset (Fin k))
    (F : Index k V → Site k V → K) (x : Index k V) (i : Site k V) :=
  if linked s A (inl x) i then F x i else 0

def maskedC (s : Fin k → Event V K) (A : Finset (Fin k)) (C : Mat (Site k V) K) :=
  Pf.masked C (A.image fun a => univ.filter (fun i => inl i ∈ side s a))

theorem cutC (C : Mat (Site k V) K) (u v : Site k V) :
    maskedC s A C u v = if linked s A u v then C u v else 0 := by
  have h : Pf.same (A.image fun a => univ.filter (fun i => inl i ∈ side s a)) u v ↔
      linked s A u v := by
    rw [linked_iff]
    constructor
    · intro d a p
      simpa only [mem_filter,mem_univ,true_and] using d _ (mem_image_of_mem _ p)
    intro d z hz
    obtain ⟨a,p,rfl⟩ := mem_image.mp hz
    simp only [mem_filter,mem_univ,true_and]
    exact d _ p
  simp only [maskedC,Pf.masked,h]

theorem low_row (F : Index k V → Site k V → K) (a : Index k V) (v : Site k V) :
    Cone.row (maskedRow s A F) a v = if linked s A (inl a) v then Cone.row F a v else 0 := by
  unfold Cone.row maskedRow
  by_cases h : linked s A (inl a) v
  · simp only [if_pos h]
  · have f : v ≠ inl a := fun d => h (by rw [d]; exact fun _ _ => Iff.rfl)
    simp [f,h]

theorem masked_equation (C : Mat (Site k V) K) (F : Index k V → Site k V → K) :
    Pf.masked (matrix C F) (A.image (side s)) = matrix (maskedC s A C) (maskedRow s A F) := by
  funext x y
  rcases x with u|a <;> rcases y with v|b
  · exact (cutC C u v).symm
  · have b₀ : Pf.same (A.image (side s)) (inl u) (inr b) ↔ linked s A (inl b) u :=
      (show _ ↔ Pf.same (A.image (side s)) (low b) (inl u) from ⟨symm,symm⟩).trans lo_link
    simp only [Pf.masked,matrix,b₀,low_row]
    split <;> simp
  · exact (show (if Pf.same (A.image (side s)) (low a) (inl v) then Cone.row F a v else 0)
      = Cone.row (maskedRow s A F) a v by rw [lo_link,low_row])
  · simp [Pf.masked,matrix]

end
end FastLDMI.Crossing
