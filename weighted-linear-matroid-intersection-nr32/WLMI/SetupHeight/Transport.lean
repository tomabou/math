import WLMI.SetupHeight.Rules

/-!
# Transport through the setup translator

The two generators may spend different times in each local routine.
They agree on numerical controls, and the translated child state is
used in exactly the positions occupied by the original child state.
-/
namespace WLMI.Setup.SafeGen
open WeightBits.SetupBits

variable {α : Type} {k n : ℕ} {φ : α → α}

theorem iter_transport {f g : ℕ → α → α × ℕ} {lf lg : ℕ → α → List Tick}
    {v w : α × ℕ} {l r : List Tick}
    (hv : w.1 = φ v.1)
    (hs : ∀ i y, (g i (φ y)).1 = φ (f i y).1)
    (h : Allowed k l → Allowed k r)
    (he : ∀ i y, Allowed k (lf i y) → Allowed k (lg i (φ y)))
    (hx : Allowed k (iterTrace f lf v l n)) :
    (Gen.iterations g w n).1 = φ (Gen.iterations f v n).1 ∧
      Allowed k (iterTrace g lg w r n) := by
  induction n with
  | zero => exact ⟨hv,h hx⟩
  | succ n ih =>
    rw [iterTrace,Allowed.append,Allowed.append] at hx
    obtain ⟨eq,hh⟩ := ih hx.1.1
    simp only [iterTrace,Gen.iterations,Model.addCost,Allowed.append,eq]
    exact ⟨hs _ _,⟨hh,hx.1.2⟩,he _ _ hx.2⟩

theorem walk_transport {f g : ℕ → α → α × ℕ}
    {p q : ℕ → ℕ → α → α × ℕ} {a b : ℕ → ℕ → α → α → α × ℕ}
    {lf lg : ℕ → α → List Tick} {lp lq : ℕ → ℕ → α → List Tick}
    {la lb : ℕ → ℕ → α → α → List Tick}
    (hf : ∀ i y, (g i (φ y)).1 = φ (f i y).1 ∧
      (Allowed k (lf i y) → Allowed k (lg i (φ y))))
    (hp : ∀ j i y, (q j i (φ y)).1 = φ (p j i y).1 ∧
      (Allowed k (lp j i y) → Allowed k (lq j i (φ y))))
    (ha : ∀ j i y z, (b j i (φ y) (φ z)).1 = φ (a j i y z).1 ∧
      (Allowed k (la j i y z) → Allowed k (lb j i (φ y) (φ z))))
    {i : ℕ} {y : α}
    (hx : Allowed k (walkTrace f p a lf lp la n i y)) :
    (Gen.traverse g q b n i (φ y)).1 = φ (Gen.traverse f p a n i y).1 ∧
      Allowed k (walkTrace g q b lg lq lb n i (φ y)) := by
  induction n generalizing i y with
  | zero => exact ⟨(hf _ _).1,(hf _ _).2 hx⟩
  | succ n ih =>
    simp only [walkTrace,Allowed.append] at hx
    obtain ⟨e₁,h₁⟩ := ih hx.1.1.1.2
    obtain ⟨e₂,h₂⟩ := ih hx.1.2
    have eq := fun z => (hp n i z).1
    simp only [Gen.traverse,Model.addCost,walkTrace,Allowed.append,e₁,eq,e₂]
    exact ⟨(ha _ _ _ _).1,⟨⟨⟨hx.1.1.1.1,h₁⟩,(hp _ _ _).2 hx.1.1.2⟩,h₂⟩,
      (ha _ _ _ _).2 hx.2⟩

end WLMI.Setup.SafeGen
