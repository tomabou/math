import FastLDMI.Frontier.Fork

/-!
# Absorption identities at a virtual leaf

These identities act on the full hyperbolic space. They do not assume
that the chosen input is a basis of a realizable real support.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}
variable {r : V → K}

theorem ignore_hub (z : r b = 0) (x : H V → K) :
    r ⬝ᵥ X b x = r ⬝ᵥ pos x := by
  apply sum_congr rfl
  intro i _
  by_cases e : i = b
  · simp [e,z]
  · rw [X_away _ _ _ e]

omit [Field K] in
theorem Y_here (b : V) (x : H V → K) : Y b x b = pos x b := by
  simp [Y,flat,bot,other,spot,pos]

omit [Field K] in
theorem Y_away (b : V) (x : H V → K) (i : V) (e : i ≠ b) : Y b x i = mom x i := by
  simp [Y,flat,bot,other,spot,mom,e]

theorem slide_part (B : Matrix V V K) (x : H V → K) :
    pos (slide B *ᵥ x) = pos x ∧ mom (slide B *ᵥ x) = B *ᵥ pos x + mom x := by
  rw [slide_mv]
  exact ⟨rfl,rfl⟩

theorem turn_fork_mv (z : r b = 0) (x : H V → K) :
    route b b (fork b r) *ᵥ x = slide (spoke b (-r)) *ᵥ x := by
  apply pair_xy b
  · rw [route_X,fork_mv,ignore_hub z]
    ext i
    by_cases e : i = b
    · subst i
      rw [X_here,(slide_part ..).2,spoke_mv]
      simp [X_here,z,add_comm]
    · rw [X_away _ _ _ e,(slide_part ..).1]
      simp [X_away _ _ _ e,Ne.symm e]
  · rw [route_Y,fork_inverse z,fork_back,Y_here]
    ext i
    by_cases e : i = b
    · subst i
      rw [Y_here,(slide_part ..).1]
      simp [Y_here,z]
    · rw [Y_away _ _ _ e,(slide_part ..).2,spoke_mv]
      simp [Y_away _ _ _ e,Ne.symm e,add_comm]

theorem turn_fork (z : r b = 0) :
    turn K {b} * basis (fork b r) * turn K {b} = slide (spoke b (-r)) :=
  Matrix.ext_of_mulVec_single fun _ => turn_fork_mv z _

theorem turn_spoke (z : r b = 0) :
    turn K {b} * slide (spoke b (-r)) * turn K {b} = basis (fork b r) := by
  rw [← turn_fork z,← Matrix.mul_assoc,← Matrix.mul_assoc,turn_twice,Matrix.one_mul,
    Matrix.mul_assoc,turn_twice,Matrix.mul_one]

theorem turn_clear (a : Alt W) (empty : ∀ i, W b i = 0) :
    turn K {b} * slide W * turn K {b} = slide W := by
  have e (x : H V → K) : W *ᵥ X b x = W *ᵥ pos x := by
    ext i
    exact ignore_hub (r:=W i) (by rw [a.skew,empty,neg_zero]) _
  have h (x : H V → K) : (W *ᵥ pos x) b = 0 := by simp [mulVec,dotProduct,empty]
  have run (x : H V → K) : slide W *ᵥ (turn K {b} *ᵥ x) =
      turn K {b} *ᵥ (slide W *ᵥ x) := by
    apply pos_mom
    · rw [(slide_part ..).1,(coordinates ..).1,(coordinates ..).1]
      ext i
      by_cases g : i = b
      · subst i
        rw [X_here,X_here,(slide_part ..).2,Pi.add_apply,h,zero_add]
      · rw [X_away _ _ _ g,X_away _ _ _ g,(slide_part ..).1]
    · rw [(slide_part ..).2,(coordinates ..).1,(coordinates ..).2,
        (coordinates ..).2,e]
      ext i
      by_cases g : i = b
      · subst i
        rw [Pi.add_apply,h,zero_add,Y_here,Y_here,(slide_part ..).1]
      · rw [Pi.add_apply,Y_away _ _ _ g,Y_away _ _ _ g,(slide_part ..).2,Pi.add_apply]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,← mulVec_mulVec,run,mulVec_mulVec,turn_twice,one_mulVec]

end
end FastLDMI.Polar.Frontier
