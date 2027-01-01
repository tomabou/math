import FastLDMI.Blocking.Partition

/-!
Signs for moving the chosen coordinates of one shell into a contiguous
block. All sign formulas are multiplicative identities over the input field.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {S T : Finset V} {i j : V} {A : Mat V K}

def shuffle (K : Type) [Field K] (S T : Finset V) : K :=
  ∏ i ∈ S, sign K T i

omit [DecidableEq V] in
theorem shuffle_ne (S T : Finset V) : shuffle K S T ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ _ => sign_ne_zero _ _)

theorem sign_union (K : Type) [Field K] (d : Disjoint S T) (i : V) :
    sign K (S ∪ T) i = sign K S i * sign K T i := prod_union d

theorem shuffle_erase (K : Type) [Field K] (hi : i ∈ S) (T : Finset V) :
    shuffle K S T = sign K T i * shuffle K (S.erase i) T :=
  (mul_prod_erase S _ hi).symm

theorem shuffle_column (K : Type) [Field K] (d : Disjoint S T) (hj : j ∈ T) :
    shuffle K S T = (-1:K)^S.card * sign K S j * shuffle K S (T.erase j) := by
  have h (x : V) (hx : x ∈ S) : sign K T x =
      (-1:K) * orient K j x * sign K (T.erase j) x := by
    have ne : x ≠ j := by rintro rfl; exact disjoint_left.mp d hx hj
    change (∏ y ∈ T, orient K x y) = _
    rw [← mul_prod_erase _ _ hj,orient_swap ne,neg_one_mul]
    rfl
  unfold shuffle
  rw [prod_congr rfl h,prod_mul_distrib,prod_mul_distrib,prod_const]
  rfl

omit [Fintype V] in
theorem erase_left (d : Disjoint S T) (hi : i ∈ S) :
    (S ∪ T).erase i = S.erase i ∪ T := by
  have h : i ∉ T := disjoint_left.mp d hi
  ext x; grind

omit [Fintype V] in
theorem erase_right (d : Disjoint S T) (hj : j ∈ T) :
    (S ∪ T).erase j = S ∪ T.erase j := by
  rw [union_comm,erase_left d.symm hj,union_comm]

theorem cross_sign (K : Type) [Field K] (d : Disjoint S T) (odd : S.card % 2 = 1)
    (hi : i ∈ S) (hj : j ∈ T) :
    sign K (S ∪ T) i * sign K ((S ∪ T).erase i) j * shuffle K (S.erase i) (T.erase j) =
      shuffle K S T * sign K S i * sign K T j := by
  have e := card_erase_add_one hi
  have ev : (S.erase i).card = 2*((S.erase i).card / 2) := by omega
  have even : (-1:K)^(S.erase i).card = 1 := by
    conv_lhs => rw [ev,pow_mul]
    simp
  have d' : Disjoint (S.erase i) T := d.mono_left (erase_subset _ _)
  rw [erase_left d hi,sign_union K d,sign_union K d',shuffle_erase K hi,shuffle_column K d' hj,
    even,one_mul]
  ac_rfl

theorem pf_separated (a : Alt A) (d : Disjoint S T)
    (zero : ∀ i ∈ S, ∀ j ∈ T, A i j = 0) :
    pf A (S ∪ T) = shuffle K S T * pf A S * pf A T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨i,hi⟩ := hs
      have dx : Disjoint (S.erase i) T := d.mono_left (erase_subset _ _)
      rw [expand_pair a (mem_union_left T hi),expand_pair a hi,erase_left d hi,sum_union dx]
      have van : ∑ j ∈ T, A i j * sign K (S ∪ T) i * sign K (S.erase i ∪ T) j *
          pf A ((S.erase i ∪ T).erase j) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [zero i hi j hj]
        simp
      rw [van,add_zero,mul_sum,sum_mul]
      refine sum_congr rfl fun j hj => ?_
      have sub := Finset.ssubset_of_subset_of_ssubset
        (erase_subset j (S.erase i)) (erase_ssubset hi)
      rw [erase_left dx hj,ih _ sub (d.mono_left sub.1) (fun x hx => zero x (sub.1 hx)),
        sign_union K d,sign_union K dx,shuffle_erase K hi,shuffle_erase K hj]
      ac_rfl
    · simp [not_nonempty_iff_eq_empty.mp hs,pf_empty,shuffle]

end
end FastLDMI.Blocking
