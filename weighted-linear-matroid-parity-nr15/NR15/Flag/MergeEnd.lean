import NR15.Flag.Merge

/-! A merge overwrites exactly the chosen interval. It neither
drops nor introduces an index. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}


theorem progress (u : a ≤ b) (v : b ≤ c) (p : Up q x a b) (r : Up q x b c)
    (w : a+t ≤ c) : Progress q x a b c g t (walk q x a b c g t) := by
  induction t with
  | zero => exact Progress.begin u v
  | succ t ih =>
    let z := walk q x a b c g t
    have h : Progress q x a b c g t z := ih (by omega)
    have l := h.left
    have d := h.right
    have m := h.size
    change Progress q x a b c g (t+1) (step q x a b c t z)
    unfold step
    dsimp only
    split
    next e =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
      refine h.add (.inl ⟨rfl,e.1,rfl,rfl⟩) (fun i => p _ i l.1) ?_
      intro i f b
      exact (show q (x z.1.1) ≤ q (x z.1.2) by omega).trans (r _ _ d.1 f b)
    next e =>
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at e
      refine h.add (.inr ⟨rfl,by omega,rfl,rfl⟩) ?_ (fun i => r _ i d.1)
      intro i f b
      exact (show q (x z.1.2) ≤ q (x z.1.1) by omega).trans (p _ _ l.1 f b)

def combine (q : Mem ℤ) (x : Mem ℕ) (a b c : ℕ) (g : Mem ℕ) :=
  (walk q x a b c g (c-a)).2

structure Piece (q : Mem ℤ) (x y : Mem ℕ) (a c : ℕ) : Prop where
  up : Up q y a c
  seen : ∀ i, a ≤ i → i < c → Within x y a c i
  fromSource : ∀ i, a ≤ i → i < c → Within y x a c i

theorem merged (u : a ≤ b) (v : b ≤ c) (p : Up q x a b) (r : Up q x b c) :
    Piece q x (combine q x a b c g) a c ∧
      ∀ j, j < a ∨ c ≤ j → combine q x a b c g j = g j := by
  have h := progress (g:=g) (t:=c-a) u v p r (by omega)
  have l := h.left
  have d := h.right
  have m := h.size
  have e := h.seen
  have w := h.fromSource
  have f := h.up
  have y := h.outside
  rw [Nat.add_sub_of_le (u.trans v)] at e w f y
  exact ⟨⟨f,fun _ _ _ => e _ (by omega),w⟩,y⟩

end NR15.Flag.Merge
