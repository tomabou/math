import FastLDMI.Core.Mask
import FastLDMI.Core.Pfaffian

/-!
# Products on disjoint supports

All signs here are in the input field. The proof is independent of
characteristic and does not require a field extension.
-/
open LDMI Finset
namespace FastLDMI.Pf

noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A B : Mat V K} {s t u : Finset V} {x y : V}

theorem expand_set (a : Alt A) (hx : x ∈ s) :
    pf A s = ∑ y ∈ s.erase x,
      A x y * (sign K s x * sign K (s.erase x) y) * pf A ((s.erase x).erase y) := by
  simpa [same] using expand_mask a ∅ hx

theorem pf_congr (a : Alt A) (b : Alt B) (h : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) :
    pf A s = pf B s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨z,hz⟩ := hn
      rw [expand_set a hz,expand_set b hz]
      refine sum_congr rfl fun i hi => ?_
      have ss : (s.erase z).erase i ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hz)
      rw [h z hz _ (mem_of_mem_erase hi),ih _ ss (fun k hk l hl => h k (ss.1 hk) l (ss.1 hl))]
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp

omit [DecidableEq V] in
theorem orient_self (x : V) : orient K x x = 1 := by simp [orient]

theorem sign_insert (hx : x ∉ s) (y : V) :
    sign K (insert x s) y = orient K y x * sign K s y := prod_insert hx

theorem sign_union (h : Disjoint s t) (x : V) :
    sign K (s ∪ t) x = sign K s x * sign K t x := prod_union h

def shuffle (K : Type) [Field K] (s t : Finset V) := ∏ x ∈ s, sign K t x

omit [DecidableEq V] in
theorem shuffle_ne (s t : Finset V) : shuffle K s t ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => sign_ne_zero _ _

theorem shuffle_erase (hx : x ∈ s) (t : Finset V) :
    shuffle K s t = sign K t x * shuffle K (s.erase x) t :=
  (mul_prod_erase _ _ hx).symm

omit [Fintype V] in
theorem erase_union' (s t : Finset V) (hx : x ∉ t) :
    (s ∪ t).erase x = s.erase x ∪ t := by ext; grind

theorem pf_product (a : Alt A) (sep : Disjoint s t) (z : ∀ i ∈ s, ∀ j ∈ t, A i j = 0) :
    pf A (s ∪ t) = shuffle K s t * pf A s * pf A t := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨k,hk⟩ := hn
      have kt : k ∉ t := disjoint_left.mp sep hk
      rw [expand_set a (mem_union_left t hk),erase_union' _ _ kt,expand_set a hk]
      have sep' : Disjoint (s.erase k) t := sep.mono_left (erase_subset ..)
      rw [sum_union sep',sum_eq_zero (s := t) (fun i hi => by rw [z k hk i hi,zero_mul,zero_mul]),
        add_zero,mul_sum,sum_mul]
      refine sum_congr rfl fun i hi => ?_
      have it : i ∉ t := disjoint_left.mp sep' hi
      have ss : (s.erase k).erase i ⊂ s :=
        Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hk)
      rw [erase_union' _ _ it,ih _ ss (sep.mono_left ss.1) (fun v hv => z v (ss.1 hv)),
        sign_union sep,sign_union sep',shuffle_erase hk,shuffle_erase hi]
      ac_rfl
    · rw [not_nonempty_iff_eq_empty.mp hn]; simp [shuffle]

end
end FastLDMI.Pf
