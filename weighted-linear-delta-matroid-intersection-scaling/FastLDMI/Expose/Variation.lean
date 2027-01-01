import FastLDMI.Expose.Product
import FastLDMI.Star.Differential

/-!
# Varying one entry of a Pfaffian

The Pfaffian is affine in each alternating pair of matrix entries.
For a family with independent parameter directions, cancellation of
the two terms forces them to vanish individually.
-/
open LDMI Finset
namespace FastLDMI.Pf
noncomputable section
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {A B : Mat V K} {s : Finset V} {x y : V} {z : K}

theorem variation (a : Alt A) (b : Alt B) (hx : x ∈ s) (hy : y ∈ s.erase x)
    (rest : ∀ i ≠ x, ∀ j ≠ x, B i j = A i j)
    (unchanged : ∀ i ≠ y, B x i = A x i) (diff : B x y = A x y + z) :
    pf B s = pf A s +
      z * (sign K s x * sign K (s.erase x) y) * pf A ((s.erase x).erase y) := by
  have fixed (i : V) : pf B ((s.erase x).erase i) = pf A ((s.erase x).erase i) := by
    refine pf_congr b a fun j hj k hk => rest j ?_ k ?_ <;> grind
  rw [expand_set b hx,expand_set a hx,← add_sum_erase _ _ hy,
      ← add_sum_erase _ (fun i => A x i * (sign K s x * sign K (s.erase x) i) *
        pf A ((s.erase x).erase i)) hy, diff,fixed,add_mul,add_mul]
  have e : (∑ i ∈ (s.erase x).erase y, B x i * (sign K s x * sign K (s.erase x) i) *
      pf B ((s.erase x).erase i)) =
      ∑ i ∈ (s.erase x).erase y, A x i * (sign K s x * sign K (s.erase x) i) *
      pf A ((s.erase x).erase i) :=
    sum_congr rfl fun i hi => by rw [fixed,unchanged i (mem_erase.mp hi).1]
  rw [e]
  ac_rfl

omit [DecidableEq V] in
theorem sign_map (f : K →+* F) (s : Finset V) (x : V) :
    f (sign K s x) = sign F s x := by
  rw [sign,map_prod,sign]
  apply prod_congr rfl
  intro i _
  unfold orient
  split <;> simp

theorem pf_map (f : K →+* F) (a : Alt A) (s : Finset V) :
    f (pf A s) = pf (fun i j => f (A i j)) s := by
  have b : Alt (fun i j => f (A i j)) := by
    constructor
    · intro i; simp [a.diag]
    · intro i j; rw [a.skew,map_neg]
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      rw [expand_set a hi,expand_set b hi,map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_mul,map_mul,map_mul,sign_map,sign_map,
        ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hi))]
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp


theorem diff_sign (D : Star.Differential K) (s : Finset V) (x : V) :
    D.d (sign K s x) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert i s hi ih =>
    rw [sign_insert hi,D.prod,ih]
    unfold orient
    split <;> simp

theorem diff_pf (D : Star.Differential K) (a : Alt A)
    (const : ∀ i j, D.d (A i j) = 0) (s : Finset V) : D.d (pf A s) = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases ne : s.Nonempty
    · obtain ⟨i,hi⟩ := ne
      rw [expand_set a hi,map_sum]
      refine sum_eq_zero fun j _ => ?_
      have sm : (s.erase i).erase j ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hi)
      rw [D.prod,D.prod,D.prod,ih _ sm,const,diff_sign,diff_sign]
      simp
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp

theorem independent (D : Star.Differential K) (a : Alt A) (b : Alt B)
    (const : ∀ i j, D.d (A i j) = 0) (fresh : D.d z ≠ 0)
    (hx : x ∈ s) (hy : y ∈ s.erase x)
    (rest : ∀ i ≠ x, ∀ j ≠ x, B i j = A i j)
    (unchanged : ∀ i ≠ y, B x i = A x i) (diff : B x y = A x y + z) :
    Reg B s ↔ Reg A s ∨ Reg A ((s.erase x).erase y) := by
  rw [regular_iff b,regular_iff a,regular_iff a,variation a b hx hy rest unchanged diff]
  let u := (s.erase x).erase y
  let q := sign K s x * sign K (s.erase x) y
  have nz : q ≠ 0 := mul_ne_zero (sign_ne_zero _ _) (sign_ne_zero _ _)
  have dz : D.d q = 0 := by unfold q; rw [D.prod,diff_sign,diff_sign]; simp
  change pf A s + z*q*pf A u ≠ 0 ↔ pf A s ≠ 0 ∨ pf A u ≠ 0
  refine ⟨?_,?_⟩
  · intro h
    by_contra! bad
    simp [bad] at h
  · intro good bad
    have e := congrArg D.d bad
    rw [map_add,diff_pf D a const,D.prod,D.prod,dz,diff_pf D a const,map_zero] at e
    have ez : pf A u = 0 := by
      simpa [mul_eq_zero,fresh,nz] using e
    simp [ez] at good bad
    exact good bad

end
end FastLDMI.Pf
