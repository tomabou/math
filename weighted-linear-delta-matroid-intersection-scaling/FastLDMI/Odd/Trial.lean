import FastLDMI.Odd.Augment

/-!
# Connecting the common solver to trial axes and V4

The trailing axis is either the second mandatory coordinate
or an explicit probe. Its column participates in the readout.
-/

namespace FastLDMI.Odd
open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur
open scoped Matrix
noncomputable section

variable {K V U : Type} [Field K] [Fintype V] [DecidableEq V]
  {A : Matrix V V K} {z x : V → K} {a : K} {J : Finset V} {r : V}

open Sum

variable [Fintype U] [DecidableEq U]
  {G : Grid V U K} {D : Finset V} {E : Finset U}
  {B T R : Change V K} {M : Matrix V V K}
  {h i : V} {u : U} {v : V ⊕ U → K}

omit [Fintype V] [Fintype U] in
theorem trial_insert (D : Finset V) (u : U) (E : Finset U) :
    D.disjSum (insert u E) = insert (inr u) (D.disjSum E) := by
  ext j; cases j <;> simp

theorem trial_line (t : Trial G (insert u E) B D J h i) (f : u ∉ E) :
    BorderedLine G (D.disjSum E) (Gᵀ (inr u)) := by
  apply principal_border t.pull.alt (by simpa using f)
  rw [← trial_insert]
  exact t.line

theorem trial_null (y : Alt G) (f : u ∉ E)
    (b : Border G (D.disjSum E) (Gᵀ (inr u)) v a) :
    Null G (D.disjSum (insert u E)) (augment (inr u) v a) := by
  rw [trial_insert]
  exact (aug_equiv y (by simpa using f) b.supp a).mpr b

theorem trial_readout (G : Grid V U K) (D : Finset V) (E : Finset U)
    (u : U) (v : V ⊕ U → K) (a : K) :
    response G (D.disjSum E) (Gᵀ (inr u)) v a ∘ inl =
      readout G D (augment (inr u) v a) := by
  ext j
  simp [response,readout,aug_mv,aug_off]

theorem trial_row (t : Trial G (insert u E) B D J h i) (f : u ∉ E)
    (r : Iso R) (w : Iso T) (p : Projects T M) (e : R * B = T * turn K D)
    (b : Border G (D.disjSum E) (Gᵀ (inr u)) v a) (n : v ≠ 0 ∨ a ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      (M⁻¹)ᵀ *ᵥ (response G (D.disjSum E) (Gᵀ (inr u)) v a ∘ inl) =
      c • zBlock (straight (B * graph D 0) J * R⁻¹) i := by
  rw [trial_readout]
  exact t.read r w p e (trial_null t.pull.alt f b)
    (aug_nonzero (by simpa using f) b.supp n)

end
end FastLDMI.Odd
