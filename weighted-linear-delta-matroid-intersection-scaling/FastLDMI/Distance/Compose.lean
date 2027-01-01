import FastLDMI.Distance.Move

/-!
# Consecutive moves require only one update of the distance labels

Taking the lower envelope after each small change gives exactly the
same entries as taking it once after adding the endpoint increments.
The distance labels can consequently be absent from the inner loop.
-/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Distance
open Numeric Arbor
noncomputable section
variable {T W I V K : Type} [DecidableEq W]
  {B : Tree T W} {S : Chart T I K} {D : MatrixD (Axes T I) W}
  {x y z : Store (Axes T I) K} {u v : W → ℕ}

omit [DecidableEq W] in
theorem shorten_add (B : Tree T W) (u v : W → ℕ) :
    (B.shorten u).shorten v = B.shorten (u + v) := by
  have e : (fun i => B.len i - (u (B.src i) + u (B.dst i)) - (v (B.src i) + v (B.dst i))) =
      (fun i => B.len i - ((u+v) (B.src i) + (u+v) (B.dst i))) := by
    funext i; simp only [Pi.add_apply]; omega
  simp only [Tree.shorten,e]

omit [DecidableEq W] in
theorem legal_left (l : B.Legal (u + v)) : B.Legal u := by
  intro e h; have k := l e h; simp only [Pi.add_apply] at k; omega

omit [DecidableEq W] in
theorem legal_right (l : B.Legal (u + v)) : (B.shorten u).Legal v := by
  intro e h
  have k := l e h
  simp only [Tree.shorten,Pi.add_apply] at k ⊢; omega

theorem path_monotone (h : B.Shape) (l : B.Legal v) {i j : W}
    (a : i ∈ B.verts) (b : j ∈ B.verts) :
    (B.shorten v).metric i j ≤ B.metric i j - v j := by
  by_cases y : i = j
  · simp [y,Tree.metric_self]
  obtain ⟨_,w⟩ := h.path l a b y
  omega

theorem project_project (h : B.Shape) (l : (B.shorten u).Legal v) (d : W → ℕ) :
    project (B.shorten u) v (project B u d) = project B (u+v) d := by
  funext x
  apply le_antisymm
  · obtain ⟨i,a,y⟩ := project_eq (u+v) d x h.nonempty
    have z := project_le v (project B u d) x (B := B.shorten u) (y := i) a
    have := project_direct d u a
    rw [shorten_add] at z
    simp only [Pi.add_apply] at y
    omega
  obtain ⟨j,b,y⟩ := project_eq v (project B u d) x (h.shorten u).nonempty
  obtain ⟨i,a,w⟩ := project_eq u d j h.nonempty
  have p := path_monotone (h.shorten u) l a b
  have z := project_le (u+v) d x a
  have := (B.shorten (u+v)).metric_triangle i j x
  rw [shorten_add] at y p
  simp only [Pi.add_apply] at z
  by_cases k : i = j
  · subst i; simp only [Tree.metric_self] at w; omega
  obtain ⟨_,q⟩ := (h.shorten u).path l a b k
  rw [shorten_add] at q
  omega

theorem shift_shift (h : B.Shape) (l : (B.shorten u).Legal v) (D : MatrixD V W) :
    shift (B.shorten u) v (shift B u D) = shift B (u+v) D :=
  funext fun _ => project_project h l _

theorem duration_add (P : Finset W) (a b : ℕ) :
    duration P a + duration P b = duration P (a+b) := by
  funext i; by_cases h : i ∈ P <;> simp [duration,h]

variable [DecidableEq T] [DecidableEq I] [Field K]

theorem Travels.add (a : Travels B S D x y u)
    (b : Travels (B.shorten u) S (shift B u D) y z v)
    (sh : B.Shape) (l : (B.shorten u).Legal v) : Travels B S D x z (u+v) := by
  refine ⟨?_,?_⟩
  · have h := b.1
    rwa [shift_shift sh l,shorten_add] at h
  intro i e
  rw [b.2 _ e,a.2 _ e]
  simp only [Tree.shorten,Pi.add_apply,Nat.cast_add]; omega

end
end FastLDMI.Distance
