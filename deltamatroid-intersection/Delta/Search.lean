module

public import Delta.Profile
public import Delta.Simulation

/-! Elementwise tests. A collective zero test never appears as a primitive. -/
@[expose] public section

namespace Delta
open Finset Matrix View
noncomputable section

variable {F X I J : Type*} [Field F] {Γ Δ : View X F} {r : Rate}

/-- Exhaust a finite list of cells. Separate tests for different cells can
have different answers on different branches. -/
theorem Plan.inspect [Fintype I] {f : I → X → F} (hf : ∀ i, Γ.Has (f i)) :
    Plan r Γ (Fintype.card I) fun Δ => ∀ i, UniformZero Δ (f i) := by
  have h (i : I) : Plan r Γ 1 fun Δ => UniformZero Δ (f i) :=
    Plan.test (n := 0) (hf i)
      (Plan.done (.inl fun _ hw => hw.2)) (Plan.done (.inr fun _ hw => hw.2))
  have hu (i : I) (Λ Θ : View X F) (e : Λ ≤ Θ) (h : UniformZero Λ (f i)) :
      UniformZero Θ (f i) :=
    h.imp (fun hn w hw => hn _ (e.1 w hw)) fun hn w hw => hn _ (e.1 w hw)
  simpa using Plan.uniform (P := fun i Δ => UniformZero Δ (f i)) hu h

theorem Plan.search [Fintype I] {f : I → X → F} (hf : ∀ i, Γ.Has (f i)) :
    Plan r Γ (Fintype.card I) fun Δ =>
      (∃ i, ∀ w, Δ.live w → f i w ≠ 0) ∨ (∀ i w, Δ.live w → f i w = 0) := by
  refine (Plan.inspect hf).post ?_
  intro Δ _ h
  by_cases he : ∃ i, ∀ w, Δ.live w → f i w ≠ 0
  · exact .inl he
  · exact .inr (fun i => (h i).resolve_right fun h => he ⟨i,h⟩)

variable [Fintype I] [Fintype J] [DecidableEq J]
variable {A : X → Matrix I J F} {s : J → ℕ}

def Found (A : X → Matrix I J F) (s : J → ℕ) (Γ : View X F) : Prop :=
  ∃ P L, Γ.Mat L ∧ ∀ w, Γ.live w → Profile (A w) s P (L w)

theorem Found.mono (h : Found A s Γ) (e : Γ ≤ Δ) : Found A s Δ := by
  obtain ⟨P,L,hL,hp⟩ := h
  exact ⟨P,L,hL.mono e,fun w hw => hp w (e.1 w hw)⟩

theorem Found.zero (s : J → ℕ) (ha : ∀ w, Γ.live w → A w = 0) : Found A s Γ :=
  ⟨∅,fun _ => 0,fun _ _ => Γ.zero,fun w hw => by rw [ha w hw]; exact Profile.zero _⟩

theorem profile_single (h : Γ.Mat A) (s : J → ℕ) (hc : Fintype.card J = 1) :
    Plan r Γ (Fintype.card I + 1) (Found A s) := by
  classical
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp hc
  refine (Plan.search (f := fun i w => A w i j) (fun i => h i j)).bind ?_
  rintro Δ e (⟨p,hp⟩|hz)
  · let L := fun w => of fun (_ : J) (i : I) => if i = p then 1 / A w p j else 0
    refine (Δ.one.ratio ((h p j).mono e)).post ?_
    intro Θ e' hq
    refine ⟨univ,L,?_,?_⟩
    · intro a i
      by_cases hi : i = p
      · subst i
        exact hq.congr fun _ _ => by simp [L]
      · exact Θ.zero.congr fun _ _ => by simp [L,hi]
    · intro w hw
      have he : L w * A w = 1 := by
        ext a b
        rw [hj a, hj b, Matrix.one_apply_eq, Matrix.mul_apply, sum_eq_single p]
        · simp [L, hp _ (e'.1 _ hw)]
        · intro i _ hi; simp [L,hi]
        · simp
      constructor
      · rw [Matrix.mul_assoc, he, Matrix.mul_one]
      · simp
      · simp [he]
      · intro a b
        rw [hj a, hj b]; simp
  · apply Plan.pure
    refine Found.zero s (fun w hw => ?_)
    ext i k
    rw [hj k]
    exact hz i w hw

end
end Delta
