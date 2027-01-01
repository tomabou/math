import FastLDMI.Tier.Sectional.Vector

/-! # Testing a principal exchange independently on two blocks -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}

def probe (F : Polar.Change I K) (x : I → K) : I → K :=
  mom (F *ᵥ Sum.elim 0 x)

def Stable (F : Polar.Change I K) : Prop :=
  ∀ x, probe F x = 0 → x = 0

theorem probe_split (a : Split (lift C) (lift C) F) (x : I → K) :
    probe F (vector C x) = vector C (probe F x) := by
  have z : (Sum.elim (0:I → K) (vector C x)) =
      vector (lift C) (Sum.elim 0 x) := by
    ext i
    cases i with
    | inl i => simp [vector]
    | inr i => rfl
  rw [probe,z,a.mv,mom_cut]
  rfl

theorem probe_here (a : Split (lift C) (lift C) F) (x : I → K) (u : C i) :
    probe (part (lift C) F) x i = probe F x i :=
  a.part_mv _ (show lift C (inr i) from u)

theorem probe_away (x : I → K) (u : ¬ C i) :
    probe (part (lift C) F) x i = x i :=
  part_mv_out (show ¬ lift C (inr i) from u) _ F

theorem Stable.part (a : Stable F) (z : Split (lift C) (lift C) F) :
    Stable (Sectional.part (lift C) F) := by
  intro x h
  have v : vector C x = x := by
    ext i
    by_cases d : C i
    · rw [vector_here d]
    rw [vector_away d]
    exact (congrFun h i).symm.trans (probe_away _ d)
  apply a
  rw [← v,probe_split z]
  ext i
  by_cases d : C i
  · rw [vector_here d,← probe_here z x d,h]
  exact vector_away d _

theorem Stable.restrict (a : Stable (Sectional.part (lift C) F))
    (z : Split (lift C) (lift C) F) {x : I → K} (h : probe F x = 0) (v : C i) :
    x i = 0 := by
  have t : probe (Sectional.part (lift C) F) (vector C x) = 0 := by
    ext j
    by_cases d : C j
    · rw [probe_here z _ d,probe_split z,h,vector_zero]
    rw [probe_away _ d,vector_away d]; rfl
  rw [← vector_here v x,a _ t]
  rfl

theorem stable_iff (z : Split (lift C) (lift C) F) :
    Stable F ↔ Stable (part (lift C) F) ∧ Stable (part (lift (also C)) F) := by
  have v : Split (lift (also C)) (lift (also C)) F := by
    rw [lift_other]
    exact z.other
  constructor
  · exact fun a => ⟨a.part z,a.part v⟩
  rintro ⟨a,b⟩ x h
  ext i
  by_cases t : C i
  · exact a.restrict z h t
  exact b.restrict v h t

def trial (F : Polar.Change I K) (U W : Finset I) :=
  turn K W * (F * turn K U)

theorem trial_split (z : Split (lift C) (lift C) F) (U W : Finset I) :
    Split (lift C) (lift C) (trial F U W) :=
  (split_turn C W).mul (z.mul (split_turn C U))

theorem trial_part (z : Split (lift C) (lift C) F) (U W : Finset I) :
    part (lift C) (trial F U W) =
      trial (part (lift C) F) (within C U) (within C W) := by
  rw [trial,part_mul (split_turn C W) (z.mul (split_turn C U)),
    part_mul z (split_turn C U),part_turn,part_turn,trial]

end
end FastLDMI.Tier.Sectional
