import NR15.Root.Slots

/-! Strict upper terms vanish at each successive substitution. The
proof is valid even when equal-weight candidate labels are incomparable. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slots
open Finset Submodule
variable {F J I M : Type} [Field F] [AddCommGroup M] [Module F M]
  [Fintype J] [DecidableEq J] {Y : J → Type}
  {T : (J → M) → F} {x : J → M} {a b c : ∀ i, Y i} {u : ∀ i, Y i → M}
  {rank : ∀ i, Y i → ℕ} {i : J}

def upper (rank : ∀ i, Y i → ℕ) (a : ∀ i, Y i) (i : J) :=
  {y | rank i (a i) < rank i y}

def above (rank : ∀ i, Y i → ℕ) (a : ∀ i, Y i) (i : J) :=
  {y | y = a i ∨ rank i (a i) < rank i y}

def Weak (rank : ∀ i, Y i → ℕ) (a b : ∀ i, Y i) :=
  ∀ i, b i ∈ above rank a i

theorem Weak.refl : Weak rank a a := fun _ => Or.inl rfl

theorem Weak.trans (x : Weak rank a b) (y : Weak rank b c) : Weak rank a c := by
  intro i
  rcases y i with t|t
  · rw [t]; exact x i
  rcases x i with u|u
  · exact Or.inr (u ▸ t)
  exact Or.inr (u.trans t)

theorem upper_span :
    span F (u i '' upper rank a i) ≤ span F (u i '' above rank a i) :=
  span_mono (Set.image_mono (fun _ h => Or.inr h))

theorem in_span : u i (a i) ∈ span F (u i '' above rank a i) :=
  subset_span ⟨_,Or.inl rfl,rfl⟩

def Triangular (F : Type) [Field F] [Module F M] (u : ∀ i, Y i → M)
    (rank : ∀ i, Y i → ℕ) (a : ∀ i, Y i) (x : J → M) :=
  ∀ i, ∃ t : F, t ≠ 0 ∧ x i - t • u i (a i) ∈ span F (u i '' upper rank a i)

theorem Triangular.fits (h : Triangular F u rank a x) :
    Allowed (F := F) u (above rank a) x := by
  intro i
  obtain ⟨t,_,l⟩ := h i
  have z := add_mem (upper_span (rank := rank) (a := a) l) (smul_mem _ t (in_span (a := a)))
  simpa only [sub_add_cancel] using z

structure Maximal (T : (J → M) → F) (u : ∀ i, Y i → M)
    (rank : ∀ i, Y i → ℕ) (a : ∀ i, Y i) : Prop where
  valid : T (evaluate u a) ≠ 0
  top : ∀ b, Weak rank a b → T (evaluate u b) ≠ 0 → b = a

theorem Maximal.cancel (h : Maximal T u rank a) (lin : Separate F T)
    (l : Allowed (F := F) u (above rank a) x)
    (z : x i ∈ span F (u i '' upper rank a i)) : T x = 0 := by
  by_contra p
  let s := fun j => if j = i then upper rank a j else above rank a j
  have w : Allowed (F := F) u s x := by
    intro j
    by_cases e : j = i
    · subst j; simpa only [s,ite_eq_left rfl] using z
    simpa only [s,ite_eq_right e] using l j
  obtain ⟨b,y,v⟩ := lift lin a w p
  have g : Weak rank a b := by
    intro j
    have t := y j
    dsimp only [s] at t
    split at t
    · exact Or.inr t
    exact t
  have t := y i
  rw [h.top b g v] at t
  simp [s,upper] at t

theorem Maximal.realize (h : Maximal T u rank a) (lin : Separate F T)
    (l : Triangular F u rank a x) : T x ≠ 0 := by
  let mix := fun (D : Finset J) (i : J) => if i ∈ D then x i else u i (a i)
  have bound (D : Finset J) : Allowed (F := F) u (above rank a) (mix D) := by
    intro i
    unfold mix
    split
    · exact l.fits i
    exact in_span
  have good (D : Finset J) : T (mix D) ≠ 0 := by
    induction D using Finset.induction_on with
    | empty =>
      simp only [mix,notMem_empty,ite_false]
      exact h.valid
    | @insert i D hi ih =>
      obtain ⟨t,nt,s⟩ := l i
      let z := x i - t • u i (a i)
      obtain ⟨f,ef⟩ := lin (mix D) i
      have c : f z = 0 := by
        rw [ef]
        exact h.cancel (i := i) lin
          (allowed_update (bound D) (upper_span (rank := rank) (a := a) s))
          (by rw [Function.update_self]; exact s)
      have same : Function.update (mix D) i (u i (a i)) = mix D := by
        have eq : u i (a i) = mix D i := (ite_eq_right hi).symm
        rw [eq,Function.update_eq_self]
      have next : Function.update (mix D) i (x i) = mix (insert i D) := by
        funext j
        by_cases eq : j = i
        · subst j; simp [mix]
        simp [mix,eq]
      dsimp only [z] at c
      rw [map_sub,map_smul,smul_eq_mul,ef,ef,same,next,sub_eq_zero] at c
      rw [c]
      exact mul_ne_zero nt ih
  simpa [mix] using good univ

end NR15.Root.Slots
