import NR15.Tier.EvenCode

/-! Identity seed and ordinary regularity of a full parity basis. -/
set_option autoImplicit false
namespace NR15.Tier.Builder
open NR53 Matrix NR53.Skew
variable {F : Type} [Field F]

theorem regular_of_free {r p : ℕ} {A : Mat F r p} {J : Selection p}
    (h : Free A J) (size : 2 * J.card = r) :
    Regular (bipartite (selected A J)) := by
  have a := Matrix.mulVec_injective_iff.mpr (free_iff.mp h)
  have b : Function.Injective (selected A J)ᵀ.mulVec := by
    rw [Matrix.mulVec_injective_iff, linearIndependent_iff_card_eq_finrank_span,
      Set.finrank, ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_transpose, h, size,
      Fintype.card_fin]
  intro x hx
  obtain ⟨l,r⟩ := (bipartite_iff _ _).mp hx
  have x₁ := a (l.trans (mulVec_zero _).symm)
  have x₂ := b (r.trans (mulVec_zero _).symm)
  ext i
  cases i with
  | inl i => exact congrFun x₂ i
  | inr i => exact congrFun x₁ i

variable (x : Input F)
def seedSet : Selection (even x).pairs := (even x).decode (start x)

theorem mem_seed (j : Fin (even x).pairs) : j ∈ seedSet x ↔ j.val < black x := by
  rw [seedSet, NR53.Input.decode, Finset.mem_filter]
  change _ ∧ tab false (limit x) (fun j => decide (j < black x)) j.val = true ↔ _
  rw [tab_in _ _ (show j.val < limit x from j.isLt)]
  simp

def atSeed (j : Fin (black x)) : ↥(seedSet x) :=
  ⟨⟨j, j.isLt.trans_le (Nat.le_add_right _ (count x))⟩, (mem_seed _ _).mpr j.isLt⟩

theorem seed_bij : Function.Bijective (atSeed x) := by
  constructor
  · exact fun i j h => Fin.ext (congrArg (fun j : ↥(seedSet x) => j.val.val) h)
  · intro j
    exact ⟨⟨j.val.val, (mem_seed _ _).mp j.property⟩, rfl⟩

theorem card_seed : (seedSet x).card = black x := by
  simpa using (Fintype.card_congr (Equiv.ofBijective _ (seed_bij x))).symm

theorem size_seed : 2 * (seedSet x).card = (even x).rows := by
  rw [card_seed]; rfl

theorem leg_val (t : Bool) : NR53.leg t = t.toNat := by cases t <;> rfl

theorem even_at (i : Fin (even x).rows) (j : Fin (even x).pairs) (t : Bool) :
    (even x).matrix i (j,t) = evenValue x i.val (2*j.val + t.toNat) := by
  have m : j.val < limit x := j.isLt
  have n : 2*j.val+t.toNat < 2*limit x := by cases t <;> simp <;> omega
  change rectangle (2*black x) (2*limit x) (evenValue x) i.val (2*j.val + NR53.leg t) = _
  rw [leg_val, rectangle_in _ (show i.val < 2*black x from i.isLt) n]

theorem even_price (j : Fin (even x).pairs) : (even x).weight j = price x j.val := by
  exact tab_in _ _ (show j.val < limit x from j.isLt)

def axis (j : ↥(seedSet x) × Bool) : Fin (even x).rows :=
  ⟨2*j.1.val.val + j.2.toNat, by
    have n := (mem_seed x j.1.val).mp j.1.property
    change _ < 2*black x
    cases j.2 <;> simp <;> omega⟩

theorem axis_inj : Function.Injective (axis x) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  have e : 2*i.val.val+c.toNat = 2*j.val.val+d.toNat := congrArg Fin.val h
  apply Prod.ext
  · apply Subtype.ext
    apply Fin.ext
    cases c <;> cases d <;> simp at e <;> omega
  · cases c <;> cases d <;> simp at e ⊢ <;> omega

theorem seed_free : Free (even x).matrix (seedSet x) := by
  have e : (selected (even x).matrix (seedSet x)).col =
      (fun i => Pi.single i (1:F)) ∘ axis x := by
    ext j i
    change (even x).matrix i (j.1.val,j.2) = (Pi.single (axis x j) 1 : Fin (even x).rows → F) i
    rw [even_at]
    have n : 2*j.1.val.val+j.2.toNat < 2*black x := (axis x j).isLt
    by_cases eq : i = axis x j
    · subst i; simp [evenValue, n, unit, axis]
    · have miss : i.val ≠ 2*j.1.val.val+j.2.toNat := fun t => eq (Fin.ext t)
      simp [evenValue, n, unit, miss, eq]
  rw [free_iff, e]
  exact (Pi.linearIndependent_single_one _ _).comp _ (axis_inj x)

end NR15.Tier.Builder
