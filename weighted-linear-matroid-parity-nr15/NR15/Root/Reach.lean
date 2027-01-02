import NR15.Root.Visible

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


variable {W : Set (I → F)}
def Known (K : Matrix I I F) (L : List (Gate I F)) (f : I → F) (T : Finset I) :=
  ∀ x, On T x → ¬Seen L f x → ∀ i ∉ T, K i ⬝ᵥ x = 0
def Later (K : Matrix I I F) (W : Set (I → F)) (T : Finset I) :=
  ∀ x ∈ W, ∀ i ∈ T, K i ⬝ᵥ x = 0

structure Group (K : Matrix I I F) (h : I → I) (S : Finset I) (W : Set (I → F))
    (M : List (Gate I F)) : Prop extends Barrier K h S W where
  all : ∀ v ∈ M, v.1 ∈ W
  copy : ∀ a x, x ∈ W → a ⬝ᵥ x ≠ 0 → ∀ v ∈ M, ∃ w ∈ M, w.2 = v.2 ∧ a ⬝ᵥ w.1 ≠ 0
  dual : ∀ z, (∀ x ∈ W, x ⬝ᵥ K *ᵥ z = 0) → (∀ v ∈ M, v.2 ⬝ᵥ z = 0) →
    ∀ i ∈ S, K i ⬝ᵥ z = 0

theorem Known.wake (a : Known K L f T) (s : DNS.Spine.Stars K h)
    (b : Saturated K h f) (r : Barrier K h S W) (t : S ⊆ T) (q : S ≠ univ)
    (d : Later K W (T \ S)) : OpenAt L f W := by
  by_contra! n
  have u (x) (m : x ∈ W) : ¬ Seen L f x := fun c => n ⟨_,m,c⟩
  apply remote s r b q (fun x m => by_contra fun l => u x m (.direct l _))
  intro x m i y
  by_cases p : i ∈ T
  · exact d _ m i (mem_sdiff.mpr ⟨p,y⟩)
  exact a _ ((r.axis _ m).mono t) (u x m) _ p

theorem Group.visible (a : Group K h S W M) (u : OpenAt L f W) :
    ∀ v ∈ M, ReachRow (L++M) f v.2 := by
  obtain ⟨x,m,z⟩ := u
  obtain ⟨g,c,t⟩ := z.source
  intro v y p n
  obtain ⟨w,d,k,b⟩ := a.copy _ _ m t v y
  exact (c _ b).relay d (by rwa [k])

theorem Known.extend (a : Known K L f T) (s : DNS.Spine.Stars K h)
    (b : Saturated K h f) (r : Group K h S W M) (t : S ⊆ T) (q : S ≠ univ)
    (d : Later K W (T \ S)) : Known K (L++M) f (T \ S) := by
  have z := r.visible (a.wake s b r.toBarrier t q d)
  intro y w e i p
  by_cases j : i ∈ T
  · have y₁ (x) (m : x ∈ W) : x ⬝ᵥ K *ᵥ y = 0 := by
      rw [s.form.skew,neg_eq_zero]
      exact (dot_on (a:=K *ᵥ x) (b:=0) w (fun i b => d x m i b)).trans (dotProduct_zero _)
    exact r.dual y y₁ (fun v h => by_contra fun u => e (z v h _ u)) _ (by
      by_contra n; exact p (mem_sdiff.mpr ⟨j,n⟩))
  exact a y (w.mono sdiff_subset) (fun y => e (y.more M)) i j

theorem known_start (K : Matrix I I F) (f : I → F) : Known K [] f univ :=
  fun _ _ _ i y => (y (mem_univ _)).elim

end NR15.Root.Flag
