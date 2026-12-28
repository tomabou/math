import UMP.Sweep

/-!
# The first two independent rows in the singleton sweep

When colors are the row identifiers, the deterministic scan takes
the first incident row and the first row independent of it. This
extra order information is needed to reconstruct the canonical roots
of the completed forest.
-/

namespace GMP.Search.Roots

open UMP UMP.UnitPhase UMP.Root

variable {R F : Type} [LinearOrder R] [Field F]

private theorem earliest {xs : List R} (order : xs.Pairwise (· ≤ ·))
    (all : ∀ z, z ∈ xs) {p : R → Bool} {x : R} (hit : xs.find? p = some x)
    {z : R} (yes : p z = true) : x ≤ z := by
  obtain ⟨_,as,bs,rfl,notYet⟩ := List.find?_eq_some_iff_append.mp hit
  rcases List.mem_append.mp (all z) with before|after
  · have := notYet z before
    simp [yes] at this
  · rcases List.mem_cons.mp after with rfl|tail
    · exact le_rfl
    exact (List.pairwise_cons.mp (List.pairwise_append.mp order).2.1).1 _ tail

structure First (c d : R → F) (x y : R) : Prop where
  independent : Cross c d x y
  first : ∀ z, Incident c d z → x ≤ z
  second : ∀ z, Cross c d x z → y ≤ z

variable [DecidableEq F]

theorem scan_first {c d : R → F} {x y : R} {xs : List R}
    (order : xs.Pairwise (· ≤ ·)) (all : ∀ z, z ∈ xs)
    (out : scan xs c d id = some (x,y)) : First c d x y := by
  unfold scan at out
  split at out
  · contradiction
  next a ha =>
    have lo : ∀ z, Incident c d z → a ≤ z :=
      fun _ h => earliest order all ha (decide_eq_true h)
    split at out
    · contradiction
    next b hb =>
      split at out
      · next good =>
        cases out
        refine ⟨good,lo,?_⟩
        intro z hz
        have ne : z ≠ x := fun eq => hz (by rw [eq])
        exact earliest order all hb (decide_eq_true ⟨hz.flip.left,ne⟩)
      · split at out
        · contradiction
        next v hv =>
          have cross : Cross c d a v := by simpa only [decide_eq_true_eq] using List.find?_some hv
          have ne : id a ≠ id v := fun eq => cross (by rw [show a = v from eq])
          rw [ite_eq_left ne] at out
          cases out
          exact ⟨cross,lo,fun _ h => earliest order all hv (decide_eq_true h)⟩

variable {n m : ℕ} {M : PairMatrix F n m} {Z : Finset (Fin n)} {i : Fin m} {x y : ↥Z}

theorem pivot_first (out : findPivot M Z i = some (x,y)) :
    First (fun u : ↥Z => M u.val (i,false)) (fun u => M u.val (i,true)) x y :=
  scan_first (Finset.pairwise_sort Z.attach (· ≤ ·)) (by simp) out

theorem pivot_left (out : findPivot M Z i = some (x,y)) (z : ↥Z)
    (hit : delta M i z.val y.val ≠ 0) : x.val ≤ z.val :=
  (pivot_first out).first z (Cross.left (f := y) (sub_ne_zero.mp hit))

theorem pivot_right (out : findPivot M Z i = some (x,y)) (z : ↥Z)
    (hit : delta M i x.val z.val ≠ 0) : y.val ≤ z.val :=
  (pivot_first out).second z (sub_ne_zero.mp hit)

end GMP.Search.Roots

