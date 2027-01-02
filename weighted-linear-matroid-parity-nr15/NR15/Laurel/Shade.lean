import NR15.Laurel.Law

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

def Hue (s : Fin n → ℤ) (t : ℤ) (v : Mem F) :=
  ∀ i : Fin n, v i.val ≠ 0 → s i = t

def Paint (x : Refill.File F) (s : Fin n → ℤ) :=
  ∀ k < x.count, Hue s (s (pivot n x k)) (x.vectors k)

def Inside (x : Refill.File F) (k : ℕ) (Z : Set (Fin n)) :=
  ∀ i : Fin n, x.vectors k i.val ≠ 0 → i ∈ Z ∧ pivot n x k ∈ Z

theorem dye (q : Taped (Refill.tag x n).Known θ o α π p s P A)
    (u : o ≤ k) (d : k < o+α.nodes) :
    Inside x k α.zone ∧ Hue s (s (pivot n x k)) (x.vectors k) := by
  induction q with
  | void => simp [Spin.Structure.nodes] at d;omega
  | pair => simp [Spin.Structure.nodes] at d;omega
  | @merge o a b _ _ _ _ _ _ _ l _ z i j =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge k (o+a.nodes) with h|h
    · obtain ⟨w,v⟩ := i u h
      exact ⟨fun i e => ⟨.inl (w i e).1,.inl (w i e).2⟩,v⟩
    obtain ⟨w,v⟩ := j h d
    exact ⟨fun i e => ⟨.inr (w i e).1,.inr (w i e).2⟩,v⟩
  | @raise o a _ p _ _ _ l j v hv _ c _ held al _ _ off _ _ g ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|e
    · have r (i : Fin n) : x.vectors (o+a.nodes) i.val = v i :=
        (rectangle_in x.vectors g.valid i.isLt).symm.trans (congrFun g.row i)
      simp only [Inside,show pivot n x (o+a.nodes) = j from Old.known_pin g]
      constructor
      · intro i w
        rw [r] at w
        exact ⟨by by_contra g;exact w (off _ g),held⟩
      intro i w
      rw [r] at w
      exact (al i w).2.symm
    exact ih u e
  | adjust old _ h ih =>
    obtain ⟨w,v⟩ := ih u d
    exact ⟨w,fun i e => (h _ ((w i e).1)).2.2.symm.trans ((v i e).trans (h _ (w i e).2).2.2)⟩


end NR15.Laurel
