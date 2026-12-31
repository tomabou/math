import Rank2.Forest.ChargeInner

/-! Constructing a nonzero point is charged only to a chosen
component. The number of components plus their total size is
included in the journal at the following movement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


def buildCoeff (f : Rates) := 10000000*access f+4*⌈f.inner⌉₊

theorem build (f : Rates) (j : Design m n p) (hk : k ≤ m) (hl : k ≤ j.limit) :
    Inner.buildFee f.inner f.η k (f.charge j) ≤
      buildCoeff f*loss f m*(width k*j.rate) := by
  have hi := (Nat.mul_le_mul_left j.block (width_mono hl)).trans j.terms.read
  have hb := (side_mono f.positive.le (width_mono hk)).trans (slack f m)
  have hq : width k*root (width k)*root (width k) ≤ 4*j.rate := by
    refine le_trans ?_ (third_rate j)
    gcongr
    · exact width_mono hl
    · exact root_mono (width_mono hl)
    · exact root_mono (width_mono hl)
  unfold buildCoeff Inner.buildFee
  rw [add_mul,add_mul]
  refine Nat.add_le_add ?_ ?_
  · unfold Inner.squareCost
    calc
      _ ≤ 10000000*(width k)^2*(access f*j.block) := Nat.mul_le_mul_left _ (charge ..)
      _ = 10000000*access f*(width k*(j.block*width k)) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (loss_pos ..))
        (Nat.mul_le_mul_left _ hi)
  · apply Nat.ceil_le.mpr
    calc
      _ ≤ (⌈f.inner⌉₊:ℝ) * (width k*(width k*
          (root (width k)*(root (width k)*(MM.side (width k) f.η:ℝ))))) :=
        mul_le_mul (Nat.le_ceil _) (half (width_pos _)) (by positivity) (by positivity)
      _ ≤ _ := by
        norm_cast
        rw [show ∀ a i r t : ℕ, a*(i*(i*(r*(r*t)))) = a*t*(i*(i*r*r)) from
          fun _ _ _ _ => by ring]
        exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ hb)
          (Nat.mul_le_mul_left _ hq)).trans_eq (by ring)

variable {K : Type} [Field K] {Y : Memory m p}
    {o : Visit Y} {C : Mid m K} {R : EntryTable m p K} {a q : Probe p K}

def chosen (f : Rates) (j : Design m n p) (o : Visit Y) :=
  ∑ i ∈ o.reply.chosen, Inner.invoices Y.forest f.inner f.η (f.charge j) i

theorem in_range (ho : o.Valid j.single j.limit C R a q)
    {i : Y.nodes} (hi : i ∈ o.reply.seen) : Inner.size Y.forest i ≤ j.limit :=
  (Ballot.target.mp (o.first.pending_target j.single j.limit (ho.poll.tested hi))).2

theorem size_sum (o : Visit Y) :
    ∑ i ∈ o.reply.chosen, width (Inner.size Y.forest i) ≤ o.demand + o.volume := by
  have hh := Finset.card_le_card o.jobs_touched.2
  simp only [Visit.demand,Visit.volume,width,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,mul_one]
  omega

theorem chosen_le (f : Rates) (ho : o.Valid j.single j.limit C R a q) :
    chosen f j o ≤ buildCoeff f*loss f m*((o.demand+o.volume)*j.rate) := by
  refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right j.rate (size_sum o)))
  rw [Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi =>
    build f j (Charge.count_le _) (in_range ho (ho.poll.found hi))

end Rank2.Forest.Epoch.Finance

