import FastLDMI.Frontier.Ground

/-!
# Pulling back a contact and a linear change

The mandatory coordinates are left fixed by the position basis.
Only the two matrix products in the congruence need a fast method.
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

omit [DecidableEq V] [DecidableEq U] in
theorem pad_mv (B : Matrix V V K) (x : H V → K) (t : U → K) :
    pad U B *ᵥ joined x t = Sum.elim (B *ᵥ pos x) 0 := by
  simp [pad,joined,fromBlocks_mulVec,Function.comp_def]

omit [DecidableEq U] in
theorem Fits.contact (G : Grid V U K) (B : Matrix V V K) (x : H V → K) (t : U → K)
    (E : Finset U) :
    Fits (G + pad U (-B)) E x t ↔ Fits G E (slide B *ᵥ x) t := by
  have j : joined (slide B *ᵥ x) t = joined x t := by rw [joined,(slide_part ..).1]
  have k (i : V) : ((G + pad U (-B)) *ᵥ joined x t) (inl i) = mom x i ↔
      (G *ᵥ joined (slide B *ᵥ x) t) (inl i) = mom (slide B *ᵥ x) i := by
    rw [j,add_mulVec,pad_mv,neg_mulVec,(slide_part ..).2]
    simp only [Pi.add_apply,Sum.elim_inl,Pi.neg_apply]
    rw [← sub_eq_add_neg,sub_eq_iff_eq_add']
  have a (i : U) : ((G + pad U (-B)) *ᵥ joined x t) (inr i) =
      (G *ᵥ joined (slide B *ᵥ x) t) (inr i) := by simp [j,add_mulVec,pad_mv]
  constructor
  · exact fun e => ⟨e.support,fun i => (k i).mp (e.phys i),fun i h =>
      (a i).symm.trans (e.aux i h)⟩
  · exact fun e => ⟨e.support,fun i => (k i).mpr (e.phys i),fun i h =>
      (a i).trans (e.aux i h)⟩

omit [DecidableEq U] in
theorem Pull.contact (c : Pull G E A) (a : Alt B) :
    Pull (G + Frontier.pad U (-B)) E (A * slide B) :=
  c.next (slide_iso a) (alt_sum c.alt (pad_alt U (alt_neg a)))
    (fun x t => Fits.contact _ _ x t _)

def act (U : Type) [DecidableEq U] (L : Matrix V V K) : Grid V U K :=
  fromBlocks L 0 0 1

omit [DecidableEq V] in
theorem act_mv (L : Matrix V V K) (v : V ⊕ U → K) :
    act U L *ᵥ v = Sum.elim (L *ᵥ (v ∘ inl)) (v ∘ inr) := by
  simp [act,fromBlocks_mulVec]

omit [DecidableEq V] in
theorem act_back (L : Matrix V V K) (v : V ⊕ U → K) :
    (act U L)ᵀ *ᵥ v = Sum.elim (Lᵀ *ᵥ (v ∘ inl)) (v ∘ inr) := by
  simp [act,fromBlocks_transpose,fromBlocks_mulVec]

theorem congr_alt (a : Alt G) (N : Grid V U K) : Alt (Nᵀ * G * N) := by
  apply Star.alt_of_quad
  intro z
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

theorem Fits.linear (G : Grid V U K) (l : IsUnit L.det) (x : H V → K) (t : U → K)
    (E : Finset U) :
    Fits ((act U L)ᵀ * G * act U L) E x t ↔ Fits G E (basis L *ᵥ x) t := by
  have eval : ((act U L)ᵀ * G * act U L) *ᵥ joined x t =
      Sum.elim (Lᵀ *ᵥ ((G *ᵥ joined (basis L *ᵥ x) t) ∘ inl))
        ((G *ᵥ joined (basis L *ᵥ x) t) ∘ inr) := by
    rw [← mulVec_mulVec,← mulVec_mulVec,act_back,act_mv,joined,joined,projects_basis L x]
    rfl
  have k :
      (∀ j, (((act U L)ᵀ * G * act U L) *ᵥ joined x t) (inl j) = mom x j) ↔
      (∀ j, (G *ᵥ joined (basis L *ᵥ x) t) (inl j) = mom (basis L *ᵥ x) j) := by
    rw [eval]
    change (∀ j, (Lᵀ *ᵥ _) j = _) ↔ _
    constructor
    · intro e
      have w := congrArg ((L⁻¹)ᵀ *ᵥ ·) (funext e)
      dsimp only at w
      rw [mulVec_mulVec,← transpose_mul,mul_nonsing_inv _ l,transpose_one,one_mulVec] at w
      rw [show mom (basis L *ᵥ x) = (L⁻¹)ᵀ *ᵥ mom x by rw [basis_mv]; rfl]
      exact congrFun w
    · intro e
      have w : (G *ᵥ joined (basis L *ᵥ x) t) ∘ inl = mom (basis L *ᵥ x) := funext e
      rw [w,basis_mv]
      change ∀ j, (Lᵀ *ᵥ ((L⁻¹)ᵀ *ᵥ mom x)) j = mom x j
      rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ l,transpose_one,one_mulVec]
      exact fun j => rfl
  constructor
  · exact fun e => ⟨e.support,k.mp e.phys,fun i h => by simpa only [eval] using e.aux i h⟩
  · exact fun e => ⟨e.support,k.mpr e.phys,fun i h => by rw [eval]; exact e.aux i h⟩

theorem Pull.linear (c : Pull G E A) (l : IsUnit L.det) :
    Pull ((act U L)ᵀ * G * act U L) E (A * basis L) :=
  c.next (basis_iso l) (congr_alt c.alt _) (fun x t => Fits.linear _ l x t _)

end
end FastLDMI.Polar.Frontier
