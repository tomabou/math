import NR15.Root.Chunk

/-! A prefix of the current adjacency suffices for a majority test.
The length is determined from the opposite weight in constant time. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {w : I → ℕ} {a n b : ℕ} {i j : I} {S : Finset I}
  {x : Stack}

def take (a b : ℕ) := 2*a/b+1

theorem large (h : 0 < b) : 2*a < take a b*b :=
  (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)

theorem list (i : I) (d : Stack.Lists x (S.image e)) (h : n ≤ x.1) :
    ∃ f : ℕ → I, (∀ k < n, x.2 k = e (f k)) ∧ ((List.range n).map f).Nodup ∧
      ((List.range n).map f).toFinset ⊆ S := by
  have p (k : ℕ) : ∃ j : I, k < n → j ∈ S ∧ e j = x.2 k := by
    by_cases y : k < n
    · obtain ⟨j,m,u⟩ := mem_image.mp (d.get (y.trans_le h))
      exact ⟨j,fun _ => ⟨m,u⟩⟩
    exact ⟨i,fun t => (y t).elim⟩
  choose f q using p
  refine ⟨f,fun k a => (q k a).2.symm,List.Nodup.map_on ?_ List.nodup_range,?_⟩
  · intro k a l b g
    have u := List.mem_range.mp a
    have v := List.mem_range.mp b
    exact d.inj (mem_range.mpr (u.trans_le h)) (mem_range.mpr (v.trans_le h))
      ((q k u).2.symm.trans ((congrArg e g).trans (q l v).2))
  intro k p
  obtain ⟨j,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp p)
  exact (q _ (List.mem_range.mp m)).1

theorem mass_mono_color {c : Bool}
    (r : ∀ j, χ j ≠ c → w j = b) (t : S ⊆ live χ c) : mass w S = S.card*b := by
  unfold mass
  rw [← smul_eq_mul,← sum_const]
  exact sum_congr rfl (fun _ q => r _ (mem_filter.mp (t q)).2)

theorem hit_live (f : ∀ i j, χ i = χ j → K i j = 0) : hits K i ⊆ live χ (χ i) :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,fun g => mem_hits.mp h (f _ _ g)⟩

theorem enough (d : Stack.Lists x ((hits K i).image e))
    (f : ∀ i j, χ i = χ j → K i j = 0) (m : Function.Injective e)
    (r : ∀ j, χ j ≠ χ i → w j = b) (u : 0 < b) (h : 2*a < deg K w i) :
    Enough K e χ w a i (x.front (take a b)) := by
  have y := hit_live (i:=i) f
  have p : take a b ≤ x.1 := by
    rw [d.2,card_image_of_injective _ m]
    rw [deg,mass_mono_color r y] at h
    exact (Nat.div_lt_iff_lt_mul u).mpr h
  obtain ⟨g,q,t,l⟩ := list i d p
  refine ⟨⟨g,q,t,?_,l⟩,?_⟩
  · change 2*a < mass w ((List.range (take a b)).map g).toFinset
    rw [mass_mono_color r (l.trans y),List.toFinset_card_of_nodup t,
      List.length_map,List.length_range]
    exact large u
  intro T s v
  rw [mass_mono_color r s]
  exact lt_of_lt_of_le (by have := large (a:=a) u; omega : a < take a b*b)
    (Nat.mul_le_mul_right _ v)

end NR15.Root.DNS.Chain
