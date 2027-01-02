import NR15.Cedar.Match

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

abbrev pivot (n : ℕ) [NeZero n] (x : Refill.File F) := Old.pin n x.tape
abbrev arm (n : ℕ) (x : Refill.File F) := Old.area n x.tape

structure Law (n : ℕ) [NeZero n] (x : Refill.File F) (k : ℕ) : Prop where
  pin : (x.flags k).1 = (pivot n x k).val
  inside : pivot n x k ∈ arm n x k
  one : x.vectors k (pivot n x k).val = 1
  off : ∀ i : Fin n, i ∉ arm n x k → x.vectors k i.val = 0
  base : x.price n k (pivot n x k) = (x.flags k).2.2.1
  ge : ∀ i : Fin n, x.vectors k i.val ≠ 0 → x.price n k (pivot n x k) ≤ x.price n k i

theorem law (q : Taped (Refill.tag x n).Known θ o α π p s P A)
    (f : (Refill.tag x n).Fresh o α.zone) (y : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (u : o ≤ k) (d : k < o+α.nodes) : Law n x k := by
  induction q with
  | void => simp [Spin.Structure.nodes] at d;omega
  | pair => simp [Spin.Structure.nodes] at d;omega
  | @merge o a b _ _ _ _ _ _ _ l _ z i j =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases lt_or_ge k (o+a.nodes) with h|h
    · exact i (f.sub Set.subset_union_left) (fun i g => y i (.inl g)) u h
    exact j (f.next z l.span) (fun i g => y i (.inr g)) h d
  | @raise o a _ p _ _ _ l j v hv _ c _ held al _ _ off _ _ g ih =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at d
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|e
    · have r (i : Fin n) : x.vectors (o+a.nodes) i.val = v i :=
        (rectangle_in x.vectors g.valid i.isLt).symm.trans (congrFun g.row i)
      have h := Old.previous c f y
      have z : pivot n x (o+a.nodes) = j := Old.known_pin g
      constructor
      · rw [z];exact g.pin
      · rw [z];exact (g.area j).mpr held
      · rw [z,r,hv]
      · intro i t;rw [r];exact off i (mt (g.area i).mpr t)
      · rw [z,h _ held];exact g.base.symm
      intro i w
      by_cases e : j = i
      · rw [z,e]
      rw [r] at w
      have m : i ∈ a.zone := by by_contra b;exact w (off i b)
      rw [z,h _ held,h _ m]
      exact (al.coeff i (by simpa [Wedge.offset,Skew.axis,Pi.single_apply,e,Ne.symm e] using w)).1
    exact ih f y u e
  | adjust _ _ h ih => exact ih f (fun i e => (h _ e).1.trans (y _ e)) u d


end NR15.Laurel
