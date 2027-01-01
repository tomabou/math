import FastLDMI.Frontier.Linear

/-!
# A singleton turn implemented by one fresh mandatory coordinate

No division is used. The old physical coordinate b is moved into
auxiliary u and the fresh contact has entries (b,u)=1 and (u,b)=-1.
This is the positive turn convention.
-/

open Matrix Finset Sum LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
    {A T R : Change V K} {P : Rep V K} {D J : Finset V} {E : Finset U}
    {a b i h : V} {u : U} {L W B M : Matrix V V K} {p q r : V → ℤ} {l : ℤ}
    {x y : H V → K} {t s : U → K}
variable {G G' : Grid V U K} {v w : V ⊕ U → K}

open Star (unitVec)

def fresh (K : Type) [Field K] (b : V) (u : U) : Grid V U K :=
  1 + vecMulVec (unitVec K (inl b)) (unitVec K (inr u) - unitVec K (inl b)) -
    vecMulVec (unitVec K (inr u)) (unitVec K (inr u))

def tie (K : Type) [Field K] (b : V) (u : U) : Grid V U K :=
  spoke (inr u) (unitVec K (inl b))

def relocate (G : Grid V U K) (b : V) (u : U) :=
  (fresh K b u)ᵀ * G * fresh K b u + tie K b u

theorem relocate_alt (a : Alt G) (b : V) (u : U) : Alt (relocate G b u) :=
  alt_sum (congr_alt a _) (spoke_alt _ _)

theorem fresh_mv (b : V) (u : U) (v : V ⊕ U → K) :
    fresh K b u *ᵥ v = v + (v (inr u) - v (inl b)) • unitVec K (inl b) -
      v (inr u) • unitVec K (inr u) := by
  ext i
  simp [fresh,add_mulVec,sub_mulVec,vecMulVec_mulVec,sub_dotProduct,mul_comm]

theorem fresh_back (b : V) (u : U) (v : V ⊕ U → K) :
    (fresh K b u)ᵀ *ᵥ v = v + v (inl b) • (unitVec K (inr u) - unitVec K (inl b)) -
      v (inr u) • unitVec K (inr u) := by
  ext i
  simp [fresh,transpose_sub,transpose_add,transpose_vecMulVec,add_mulVec,sub_mulVec,
    vecMulVec_mulVec]

theorem tie_mv (b : V) (u : U) (v : V ⊕ U → K) :
    tie K b u *ᵥ v = v (inr u) • unitVec K (inl b) - v (inl b) • unitVec K (inr u) := by
  ext i
  simp [tie,spoke,sub_mulVec,vecMulVec_mulVec]

theorem relocate_phys (G : Grid V U K) (b : V) (u : U) (v : V ⊕ U → K) (i : V) :
    (relocate G b u *ᵥ v) (inl i) =
      if i = b then v (inr u) else (G *ᵥ fresh K b u *ᵥ v) (inl i) := by
  rw [relocate,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,fresh_back,tie_mv]
  by_cases e : i = b
  · subst i; simp
  · simp [e]

theorem relocate_aux (G : Grid V U K) (b : V) (u : U) (v : V ⊕ U → K) (j : U) :
    (relocate G b u *ᵥ v) (inr j) =
      if j = u then (G *ᵥ fresh K b u *ᵥ v) (inl b) - v (inl b)
      else (G *ᵥ fresh K b u *ᵥ v) (inr j) := by
  rw [relocate,add_mulVec,← mulVec_mulVec,← mulVec_mulVec,fresh_back,tie_mv]
  by_cases e : j = u
  · subst j; simp; ring
  · simp [e]

theorem fresh_join (e : t u = mom x b) :
    fresh K b u *ᵥ joined x t = joined (turn K {b} *ᵥ x) (Function.update t u 0) := by
  rw [fresh_mv,joined,joined,(coordinates ..).1]
  ext j
  rcases j with j|j
  · by_cases h : j = b
    · subst j; simp [e,X_here]
    · simp [Ne.symm h,X_away _ _ _ h]
  · by_cases h : j = u
    · subst j; simp
    · simp [h]

end
end FastLDMI.Polar.Frontier
