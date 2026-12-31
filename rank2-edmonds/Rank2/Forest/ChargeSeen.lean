import Rank2.Forest.ChargeChosen

/-! An advancing ordered scan ends with the first positive
component, unless the scan was bypassed. All inspected components
are then bounded by the volume charged to the new journal. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}

variable {K : Type} [Field K] {Y : Memory m p}
    {o : Visit Y} {C : Mid m K} {R : EntryTable m p K} {a q : Probe p K}


theorem seen_width (o : Visit Y) :
    ∑ i ∈ o.reply.seen, width (Inner.size Y.forest i) ≤ 2*width m := by
  have ha : o.reply.seen.card ≤ m := (Finset.card_le_univ _).trans
    (Y.cover.bound.trans (Charge.count_le _))
  have hs : ∑ i ∈ o.reply.seen, Inner.size Y.forest i ≤ m :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (by intros; exact Nat.zero_le _)).trans (total_count_le _ Y.cover.apart)
  simp only [width,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one]
  omega

theorem short (ho : o.Valid j.single j.limit C R a q)
    (ha : o.Advance j.single j.gap) (hs : j.single = true) :
    ∀ i ∈ o.reply.seen, Inner.size Y.forest i ≤ o.volume := by
  intro i hi
  have ht := ho.poll.tested hi
  have hn : o.reply.chosen.Nonempty := by
    by_contra hc
    have he := Finset.not_nonempty_iff_eq_empty.mp hc
    have hp : ¬(o.first.starts.Nonempty ∨ o.first.outside.Nonempty) := by
      intro h
      rw [Ballot.pending,ite_eq_left ⟨hs,h⟩] at ht
      exact Finset.notMem_empty _ ht
    obtain ⟨hx,hy⟩ := not_or.mp hp
    have := o.positive j.terms.pos ha
    simp [Visit.demand,Visit.jobs,he,Finset.not_nonempty_iff_eq_empty.mp hx,
      Finset.not_nonempty_iff_eq_empty.mp hy] at this
  exact ho.poll.small hs hn i hi

theorem seen (f : Rates) (j : Design m n p)
    (ht : ∀ i ∈ o.reply.seen, Inner.size Y.forest i ≤ t) :
    Inspection.internal f j Y o ≤ 2*inquiry f*loss f m*(width m*inspection j t) := by
  calc
    _ ≤ inquiry f*loss f m*((∑ i ∈ o.reply.seen, width (Inner.size Y.forest i)) *
        inspection j t) := by
      rw [Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi => ask f j (Charge.count_le _) (ht i hi)
    _ ≤ inquiry f*loss f m*((2*width m)*inspection j t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (seen_width o))
    _ = _ := by ring

theorem medium (j : Design m n p) (hs : j.single = false) :
    width m*inspection j j.limit ≤ 6*(j.gap*j.rate) := by
  unfold inspection
  rw [add_mul,mul_add,← Nat.mul_assoc]
  have := medium_scan j hs
  have := medium_decision j hs
  omega

theorem ordered (j : Design m n p) (hs : j.single = true) (ht : t ≤ m) :
    width m*inspection j t ≤ 3*((j.gap+t)*j.rate) := by
  have h₁ : width m*j.block ≤ j.rate := by
    simpa only [j.terms.one hs,one_mul] using j.terms.scan
  have h₂ := (root_mono (width_mono ht))
  have h₃ := (Nat.mul_le_mul_left (width m) h₂).trans (fifth_rate j)
  unfold inspection
  rw [add_mul,mul_add,← Nat.mul_assoc,mul_left_comm (width m) (width t),j.terms.one hs]
  have ha := Nat.mul_le_mul h₁ (root_small (width_pos t))
  have hb := Nat.mul_le_mul_left (width t) h₃
  unfold width at *
  ring_nf at ha hb ⊢
  omega

theorem exhaustive (j : Design m n p) :
    width m*inspection j m ≤ 4*Tariffs.start m := by
  have he := Nat.mul_le_mul_left (width m) (Nat.mul_le_mul_right
    (root (width m)) (Nat.add_le_add_right (outer j) (width m)))
  have hs := starter m
  unfold inspection
  rw [add_mul _ (width m),mul_add] at he
  rw [add_mul,mul_add] at he ⊢
  omega

end Rank2.Forest.Epoch.Finance

