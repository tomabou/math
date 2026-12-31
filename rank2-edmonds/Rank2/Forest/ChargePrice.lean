import Rank2.Forest.ChargeOpening

/-! A single tariff for every merge in every retry of a pass.
The two logarithmic factors are the recursion depth and the
number of replies. The other two are the available slack of
the two independent dimensions in a merge. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch.Finance
open Internal Space Meso Meso.Delay Code Run Circuit Loop
open scoped Classical

variable {m n p c u h d w b i k t v : ℕ} {η D : ℝ}
    {f : Rates} {j : Design m n p} {T : Assets f d m p}


theorem pad (f : Rates) (m : ℕ) (hi : i ≤ k) :
    loss f m^i ≤ loss f m^k := Nat.pow_le_pow_right (loss_pos ..) hi

theorem pad_one (f : Rates) (m : ℕ) (hi : 1 ≤ k) :
    loss f m ≤ loss f m^k := by simpa using pad f m hi

theorem pad_zero (f : Rates) (m k : ℕ) :
    1 ≤ loss f m^k := by simpa using pad f m (Nat.zero_le k)

def extent (f : Rates) := 500003+2*(f.c+20)

theorem extent_le (f : Rates) (m : ℕ) :
    width (span f m) ≤ width (extent f)*width m := by
  change 1+extent f*width m ≤ (1+extent f)*width m
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (width_pos m) _

def jumpCoeff (f : Rates) :=
  ⌈f.merge⌉₊*MM.side (width (extent f)) f.η*width (extent f)*MM.side (width (extent f)) f.η

theorem jump (f : Rates) (m : ℕ) :
    boost f.η f.merge (span f m) (span f m) ≤
      jumpCoeff f*loss f m^2*root (width m) := by
  have hw := extent_le f m
  have hn := (root_mono hw).trans (root_mul (width_pos _) _)
  have hs := bulk f _ hw
  have hl := (Stripe.side_lo (width (span f m)) f.η).trans (Nat.cast_le.mpr hs)
  have hd := f.gain
  apply Nat.ceil_le.mpr
  refine (mul_le_mul (mul_le_mul (Nat.le_ceil _) hl (by positivity) (by positivity))
    (quarter (width_pos (span f m))) (by positivity) (by positivity)).trans ?_
  calc
    _ ≤ (⌈f.merge⌉₊:ℝ)*(MM.side (width (extent f)) f.η*(loss f m:ℝ))*
        ((width (extent f)*(root (width m):ℝ))*
          (MM.side (width (extent f)) f.η*(loss f m:ℝ))) := by
      push_cast
      gcongr
      · exact_mod_cast hn
      · exact_mod_cast hs
    _ = _ := by unfold jumpCoeff;push_cast;ring

theorem fuel (f : Rates) (m : ℕ) : Rates.fuel m ≤ loss f m := log_loss f m

theorem speed (f : Rates) (m : ℕ) :
    f.speed m ≤ (4+jumpCoeff f)*loss f m^2*root (width m) := by
  rw [add_mul,add_mul]
  apply Nat.add_le_add _ (jump f m)
  have hm := fuel f m
  have ht := loss_pos f m
  exact (show Rates.fuel m+2+1 ≤ 4*loss f m by omega).trans
    ((Nat.mul_le_mul_left _ (pad_one f m (by decide : 1 ≤ 2))).trans
    (Nat.le_mul_of_pos_right _ (root_pos (width_pos _))))

def flatCoeff (f : Rates) :=
  128*Circuit.overhead*extent f*access f + f.c

theorem flat (f : Rates) (j : Design m n p) :
    (f.prices j).flat ≤ flatCoeff f*loss f m^2*(j.gap*j.rate) := by
  refine le_trans ?_ (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (pad_zero f m 2)))
  unfold Rates.prices flatCoeff
  rw [add_mul]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ j.terms.first)
  calc
    _ ≤ 128*Circuit.overhead*(span f m*(access f*j.block)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (charge f j))
    _ = 128*Circuit.overhead*extent f*access f*(width m*j.block) := by
      change 128*Circuit.overhead*(extent f*width m*(access f*j.block)) = _
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ j.terms.scan

def trialCoeff (f : Rates) :=
  256*Circuit.overhead*extent f*(4+jumpCoeff f) + f.c

theorem scaled (f : Rates) (j : Design m n p) :
    (f.prices j).unit ≤ trialCoeff f*loss f m^2*j.rate := by
  unfold Rates.prices trialCoeff
  rw [add_mul,add_mul]
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (pad_zero f m 2)))
  calc
    _ ≤ 128*Circuit.overhead*(span f m*((4+jumpCoeff f)*loss f m^2*root (width m))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (speed f m))
    _ = 128*Circuit.overhead*extent f*(4+jumpCoeff f)*loss f m^2*(width m*root (width m)) := by
      unfold span extent;ring
    _ ≤ 128*Circuit.overhead*extent f*(4+jumpCoeff f)*loss f m^2*(2*j.rate) :=
      Nat.mul_le_mul_left _ (fifth_rate j)
    _ = _ := by ring

def priceCoeff (f : Rates) := 40000000*(flatCoeff f+trialCoeff f)

theorem price (f : Rates) (j : Design m n p) (k : ℕ) :
    (f.prices j).bill k ≤ priceCoeff f*loss f m^2*((j.gap+k)*j.rate) := by
  have hg := j.terms.pos
  have h₀ := (flat f j).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right j.rate (Nat.le_add_right j.gap k)))
  have h₁ := Nat.mul_le_mul (show k+1 ≤ j.gap+k by omega) (scaled f j)
  refine (Nat.mul_le_mul_left 40000000 (Nat.add_le_add h₀ h₁)).trans_eq ?_
  unfold priceCoeff
  ring

def batchCoeff (f : Rates) := 500000*priceCoeff f

theorem retries {L : ℕ} (hL : 0 < L) (hn : n ≤ L) (w : ℕ) :
    Retry.batchW n w ≤ 500000*L^2*w := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  refine le_trans (b := Retry.batchW (l+1) w) ?_ ?_
  · unfold Retry.batchW Retry.roundW Retry.growW
    gcongr
  · simp only [Retry.batchW,Retry.roundW,Retry.growW,Nat.succ_eq_add_one]
    ring_nf
    omega

theorem batch (f : Rates) (j : Design m n p) (k : ℕ) :
    Retry.batchW (Rates.fuel m) ((f.prices j).bill k) ≤
      batchCoeff f*loss f m^4*((j.gap+k)*j.rate) := by
  refine (retries (loss_pos f m) (fuel f m) _).trans
    ((Nat.mul_le_mul_left _ (price f j k)).trans_eq ?_)
  unfold batchCoeff
  ring

end Rank2.Forest.Epoch.Finance

