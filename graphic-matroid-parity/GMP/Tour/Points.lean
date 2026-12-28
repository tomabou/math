import GMP.Tour.Tables

/-!
# Paired boundary points for a rank permutation

It suffices to discover the breaks in the forward direction. The
images of these points contain every break of the inverse direction,
including the origin.
-/

namespace GMP.Tour

abbrev Points := Array (ℕ × ℕ)

def point (a : Points) (rev : Bool) (i : ℕ) :=
  let p := a[i]?.getD (0,0)
  if rev then p.swap else p

def Present (a : Points) (rev : Bool) (x : ℕ) :=
  ∃ i < a.size, (point a rev i).1 = x

structure Samples (L : ℕ) (f : ℕ → ℕ) (a : Points) (rev : Bool) : Prop where
  origin : Present a rev 0
  bound : ∀ i < a.size, (point a rev i).1 < L
  value : ∀ i < a.size, (point a rev i).2 = f (point a rev i).1
  smooth : Smooth L f (Present a rev)

variable {L x : ℕ} {f g : ℕ → ℕ} {a : Points} {rev : Bool}

namespace Samples

theorem pos (h : Samples L f a rev) : 0 < L := by
  obtain ⟨i,hi,eq⟩ := h.origin
  rw [← eq]
  exact h.bound i hi

theorem nonempty (h : Samples L f a rev) : 0 < a.size := by
  obtain ⟨i,hi,_⟩ := h.origin
  omega

theorem paired (h : Samples L f a false) (hx : Present a false x) :
    Present a true (f x) := by
  obtain ⟨i,hi,rfl⟩ := hx
  exact ⟨i,hi,h.value i hi⟩

theorem pair_iff (h : Samples L f a false) (p : Perm L f g) (hx : x < L) :
    Present a false x ↔ Present a true (f x) := by
  refine ⟨h.paired,?_⟩
  rintro ⟨i,hi,eq⟩
  change (point a false i).2 = f x at eq
  rw [h.value i hi] at eq
  have s := congrArg g eq
  rw [p.left _ (h.bound _ hi),p.left _ hx] at s
  exact ⟨i,hi,s⟩

theorem reverse (h : Samples L f a false) (p : Perm L f g) : Samples L g a true := by
  constructor
  · have zero := h.paired (h.smooth.hits_zero p h.pos h.origin)
    rwa [p.right _ h.pos] at zero
  · intro i hi
    change (point a false i).2 < L
    rw [h.value i hi]
    exact p.forward _ (h.bound i hi)
  · intro i hi
    change (point a false i).1 = g (point a false i).2
    rw [h.value i hi,p.left _ (h.bound i hi)]
  exact h.smooth.backward p h.origin (fun _ _ => h.paired)

end Samples
end GMP.Tour
