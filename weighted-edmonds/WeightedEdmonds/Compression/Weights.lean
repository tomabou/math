import WeightedEdmonds.Algorithm.Binary
import WeightedEdmonds.Compression.Lattices

/-
Recovering a bounded integer by signed comparisons. The numerator
and denominator of a quotient may have arbitrarily many bits. The
number of steps depends only on the supplied bound on the answer.
-/

noncomputable section
namespace RCost.Strong
open UCost WScaling WScaling.Compress
open Cost (Val nb ib)

def locate (b : ℕ) (v : ℤ) : ℕ → ℤ
  | 0 => -place b
  | j+1 =>
    let t := locate b v j + place (b-j)
    if t ≤ v then t else locate b v j

theorem interval {b j : ℕ} {v : ℤ} (hv : v.natAbs < 2^b) (hj : j ≤ b+1) :
    -place b ≤ locate b v j ∧ locate b v j ≤ v ∧ v < locate b v j + place (b+1-j) := by
  induction j with
  | zero =>
    rw [locate,Nat.sub_zero,place_eq,place_eq,pow_succ]
    omega
  | succ j ih =>
    obtain ⟨ha,hb,hc⟩ := ih (by omega)
    rw [show b+1-j = b-j+1 by omega,place,pow_succ] at hc
    change v < locate b v j + place (b-j)*2 at hc
    have hp : 0 < place (b-j) := pow_positive (by decide) _
    rw [locate,show b+1-(j+1) = b-j by omega]
    split <;> omega

theorem found {b : ℕ} {v : ℤ} (hv : v.natAbs < 2^b) : locate b v (b+1) = v := by
  obtain ⟨_,hl,hu⟩ := interval hv (le_refl (b+1))
  rw [Nat.sub_self,place,pow_zero] at hu
  omega

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {u v : X → ℤ}
    {b M : X → ℕ}

theorem compare_cost (hb : N E b) (hv : ∀ x, (v x).natAbs < 2^(b x))
    (h : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ t : Y → ℤ, I D t → B D (fun y => t y ≤ v (σ y))) : I E v := by
  have hs : I E (fun x => locate (b x) (v x) (b x+1)) := by
    apply I.loop (hb.add (.const 1)) (a := fun x => locate (b x) (v x))
      (UCost.RCost.place_cost hb).neg
    · intro Y σ D e j hj _ hh
      have ht := hh.add (UCost.RCost.place_cost ((hb.comp e).sub hj))
      exact I.branch (h e _ ht) ht hh
    · refine ⟨_,hb.small.bits.add (.const 2),?_⟩
      intro x j hj
      have h' := interval (hv x) hj
      rw [place_eq] at h'
      have := hv x
      exact magnitude (by omega)
  exact hs.congr fun x => found (hv x)

theorem floor_cost (hu : I E u) (hv : I E v) (hp : ∀ x, 0 < v x) (hb : N E b)
    (h : ∀ x, (u x / v x).natAbs < 2^(b x)) : I E (fun x => u x / v x) := by
  apply compare_cost hb h
  intro Y σ D e t ht
  exact ((ht.mul (hv.comp e)).le (hu.comp e)).congr fun y =>
    (Int.le_ediv_iff_mul_le (hp (σ y))).symm

theorem nearest_cost (hu : I E u) (hM : I E (fun x => (M x : ℤ))) (hp : ∀ x, 0 < M x)
    (hb : N E b) (h : ∀ x, (nearest (u x) (M x)).natAbs < 2^(b x)) :
    I E (fun x => nearest (u x) (M x)) :=
  floor_cost (((I.const 2).mul hu).add hM) ((I.const 2).mul hM)
    (fun x => by have := hp x; omega) hb h

theorem power_cost (hv : I E v) (hb : N E b) : I E (fun x => v x ^ b x) := by
  apply I.loop hb (a := fun x j => v x ^ j)
  · simpa using (I.const (E := E) 1)
  · intro Y σ D e j _ _ h
    exact (h.mul (hv.comp e)).congr fun _ => (pow_succ ..).symm
  · refine ⟨_,(hv.bits.mul hb.small.bits).add (.const 2),?_⟩
    intro x j hj
    apply magnitude
    rw [Int.natAbs_pow]
    have h := lt_two_nb (v x).natAbs
    exact (Nat.pow_le_pow_left h.le _).trans
      ((Nat.pow_mul ..).symm.le.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul (Nat.le_succ _) hj)))

end RCost.Strong

end

/-
Access to signed vectors of unbounded magnitudes in a strong-cost
environment. The maximum scan uses no input bit-length counter.
-/

noncomputable section
namespace RCost
open UCost WScaling
open Cost (Val nb ib)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n : X → ℕ} {r w : (x : X) → Weight (n x)}

def vector (K : Type) {n : ℕ} (w : Weight n) : Val K := .vec n fun i => .int (w i)

theorem vector_height {K : Type} {n h : ℕ} {w : Weight n} (H : K → ℕ) (hw : narrow h w) :
    (vector K w).height H ≤ max (nb n) (h+2) :=
  max_le (le_max_left ..) (Finset.sup_le fun i _ =>
    (magnitude (hw i).le).trans (le_max_right ..))

theorem vector_access (h : P E (fun x => vector (S.K (χ x)) (w x))) : UCost.RCost.Access E w := by
  intro Y σ D e i hi
  unfold vector at h
  exact h.get_comp e i hi

end RCost

namespace UCost.RCost.Access
open Cost (Val nb ib)
open _root_.RCost WScaling
variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n : X → ℕ} {r w : (x : X) → Weight (n x)}

theorem array (h : UCost.RCost.Access E w) (hn : N E n) : P E (fun x => vector (S.K (χ x)) (w x)) :=
  P.vec hn (fun e i hi => (h e i hi).code)

theorem uniform (h : UCost.RCost.Access E w) (hn : Small E n) :
    ∃ b, Bits E b ∧ ∀ x, narrow (b x) (w x) := by
  obtain ⟨b,hb,hv⟩ := Bits.uniform hn (a := fun x i => ib (w x i))
    (fun e i hi => (h e i hi).bits)
  exact ⟨b,hb,fun x i => (lt_two_nb _).trans_le
    (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans (hv x i)))⟩

theorem maximum (h : UCost.RCost.Access E w) (hn : N E n) :
    I E (fun x => (norm (w x) : ℤ)) := by
  obtain ⟨b,hb,hv⟩ := h.uniform hn.small
  have hp : I E (fun y => prefixMax (w y) (n y)) := by
    apply I.loop hn (a := fun y j => prefixMax (w y) j) (.const 0)
    · intro Y σ D e j hj hlt v
      exact (v.max (h e (fun y => ⟨j y,hlt y⟩) hj).abs).congr fun y =>
        (prefixMax_step _ _ (hlt y)).symm
    · exact ⟨_,hb.add (.const 2),fun y j _ => prefixMax_width (hv y) j⟩
  exact hp.congr fun _ => prefixMax_end _

theorem zero (n : X → ℕ) : UCost.RCost.Access E (n := n) (fun _ _ => 0) :=
  fun _ _ _ => I.const _

end UCost.RCost.Access

end

/-
All counters for the compression primitive and the subsequent signed
schedule are fixed polynomials in the two dimensions, independent of
any input weight length.
-/

noncomputable section
namespace RCost.Strong
open UCost WScaling WScaling.Compress
open Cost (Val nb ib)

def limit (n m : ℕ) := threshold n (radius m)
def span (n m : ℕ) := (1+(m+2)+(n+3))*(n+1)+1
def stride (n m : ℕ) := Compress.radix m (limit n m)
def spanAll (n m : ℕ) := (radius m + span n m)*n

theorem limit_pos (n m : ℕ) : 0 < limit n m := threshold_pos _ (Nat.succ_pos _)

theorem span_le (n m : ℕ) : binarySize n (radius m) < span n m := by
  apply Nat.lt_succ_of_le
  apply Nat.mul_le_mul_right
  have := radius_bits m
  omega

theorem limit_lt (n m : ℕ) : limit n m < 2 ^ span n m :=
  (threshold_bits ..).trans_lt (Nat.pow_lt_pow_right (by decide) (span_le ..))

theorem stride_pos (n m : ℕ) : 0 < stride n m := Nat.succ_pos _

theorem stride_le (n m : ℕ) : stride n m ≤ 2 ^ (radius m + span n m) := by
  rw [pow_add]
  exact Nat.succ_le_of_lt (Nat.mul_lt_mul_of_lt_of_lt Nat.lt_two_pow_self (limit_lt ..))

theorem stride_total {n m i : ℕ} (hi : i ≤ n) : stride n m ^ i ≤ 2 ^ spanAll n m :=
  (Nat.pow_le_pow_right (stride_pos ..) hi).trans
    ((Nat.pow_le_pow_left (stride_le ..) _).trans_eq (Nat.pow_mul ..).symm)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {n m : X → ℕ}

theorem radius_cost (hm : N E m) : N E (fun x => radius (m x)) :=
  ((N.const 2).mul hm).add (.const 1)

theorem span_cost (hn : N E n) (hm : N E m) : N E (fun x => span (n x) (m x)) :=
  ((((N.const 1).add (hm.add (.const 2))).add (hn.add (.const 3))).mul
    (hn.add (.const 1))).add (.const 1)

theorem spanAll_cost (hn : N E n) (hm : N E m) : N E (fun x => spanAll (n x) (m x)) :=
  ((radius_cost hm).add (span_cost hn hm)).mul hn

theorem limit_cost (hn : N E n) (hm : N E m) :
    I E (fun x => (limit (n x) (m x) : ℤ)) := by
  have hK := ((N.const 2).mul (radius_cost hm)).cast
  have hp := UCost.RCost.place_cost ((hn.add (.const 3)).div (.const 4))
  exact (power_cost (hK.mul hp) (hn.add (.const 1))).congr
    fun x => by simp [limit,threshold,place]

/-- A single uniform implementation only on the explicit small
lattices of rounded vectors. The cost requirement concerns the first
coordinate alone, as all output numerators can be recomputed. -/
def ShortMachine (S : Spec) : Prop :=
  ∀ {X : Type} {χ : X → S.I} {E : Env S χ} {n m : X → ℕ}, N E n → N E m →
    ∀ a : (x : X) → Weight (n x), UCost.RCost.Access E a →
      (∀ x, norm (a x) ≤ limit (n x) (m x)) →
      ∃ u : (x : X) → Row (a x) (limit (n x) (m x)),
        I E (fun x => (u x).q) ∧ ∀ x, (u x).Short (radius (m x))

end RCost.Strong

end

/-
One costed simultaneous approximation. Both rounding operations use
a comparison budget depending only on the rounded lattice dimension
and scale, even when the residual weights themselves are large.
-/

noncomputable section
namespace RCost.Strong
open UCost WScaling WScaling.Compress
open Cost (Val nb ib)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {n m : X → ℕ}
    {w : (x : X) → Weight (n x)}

abbrev ApproxAt (m : ℕ) {n : ℕ} (w : Weight n) := Approx m (limit n m) w

theorem rounded_cost (hn : N E n) (hm : N E m)
    (hw : UCost.RCost.Access E w) (hp : ∀ x, 0 < norm (w x)) :
    UCost.RCost.Access E (fun x => rounded (w x) (norm (w x)) (limit (n x) (m x))) := by
  intro Y σ D e i hi
  have hc := (limit_cost hn hm).comp e
  have hr := (hw.maximum hn).comp e
  refine nearest_cost (hc.mul (hw e i hi)) (M := fun y => norm (w (σ y)))
    hr (fun y => hp _) ((span_cost hn hm).comp e) ?_
  intro y
  exact ((le_norm _ (i y)).trans (rounded_le _ (hp _) _)).trans_lt (limit_lt ..)

theorem ShortMachine.approximate (h : ShortMachine S) (hn : N E n) (hm : N E m)
    (hw : UCost.RCost.Access E w) (hp : ∀ x, 0 < norm (w x)) :
    ∃ a : (x : X) → ApproxAt (m x) (w x),
      UCost.RCost.Access E (fun x => (a x).y) ∧ UCost.RCost.Access E (fun x => (a x).residual) := by
  let c x := rounded (w x) (norm (w x)) (limit (n x) (m x))
  obtain ⟨u,hq,hu⟩ := h hn hm c (rounded_cost hn hm hw hp) (fun x => rounded_le _ (hp x) _)
  let a x : ApproxAt (m x) (w x) := ofShort (hp x) (limit_pos ..) (u x) (hu x)
  have hr := hw.maximum hn
  have hq' : I E (fun x => ((a x).q : ℤ)) := hq.abs.congr fun x => (Int.natCast_natAbs _).symm
  have hy : UCost.RCost.Access E (fun x => (a x).y) := by
    intro Y σ D e i hi
    refine nearest_cost ((hq'.comp e).mul (hw e i hi)) (M := fun y => norm (w (σ y)))
      (hr.comp e) (fun y => hp _) ((span_cost hn hm).comp e) ?_
    intro y
    exact ((a (σ y)).amount (i y)).trans_lt ((a _).small.trans_lt (limit_lt ..))
  refine ⟨a,hy,?_⟩
  intro Y σ D e i hi
  exact ((hq'.comp e).mul (hw e i hi)).sub ((hr.comp e).mul (hy e i hi))

end RCost.Strong

end

/-
A forward Frank–Tardos loop. Each step takes an order-preserving
linear combination with a locally computed coefficient. The global
stride is used only in the proof of the magnitude bound.
-/

noncomputable section
namespace RCost.Strong
open UCost WScaling WScaling.Compress
open Cost (Val nb ib)

variable {n m j : ℕ} {v w r : Weight n}

theorem signed_zero (z : Weight n) : signed (fun _ => 0) z = 0 := by
  simpa using signed_linear 0 0 z z z

theorem norm_zero : norm (fun _ : Fin n => 0) = 0 :=
  Nat.eq_zero_of_le_zero (norm_le _ (fun _ => le_rfl))

theorem eq_zero (h : norm w = 0) : w = fun _ => 0 := by
  funext i
  have := le_norm w i
  omega

theorem lex_zero {a b : ℤ} {M : ℕ} (hb : b.natAbs < M) :
    (M:ℤ)*a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro hh
    have hu : (M:ℤ)*a = -b := by omega
    have hv := congrArg Int.natAbs hu
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at hv
    have ha : a = 0 := by
      by_contra hn
      have ht := Nat.le_mul_of_pos_right M (by omega : 0 < a.natAbs)
      omega
    simp [ha] at hh
    exact ⟨ha,hh⟩
  · rintro ⟨rfl,rfl⟩
    simp

def adjust (m : ℕ) (v y : Weight n) : Weight n := Compress.combine m v y

theorem adjust_signed (m : ℕ) (v y z : Weight n) :
    signed (adjust m v y) z = (factor m y : ℤ)*signed v z + signed y z := by
  simpa [adjust, Compress.combine] using signed_linear (factor m y) 1 v y z

theorem adjust_bound {y : Weight n} (hv : norm v < stride n m ^ j)
    (hy : norm y ≤ limit n m) : norm (adjust m v y) < stride n m ^ (j+1) := by
  rw [pow_succ']
  have h : norm (adjust m v y) ≤ factor m y * norm v + norm y := by
    apply norm_le
    intro i
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_norm _ _)) (le_norm _ _)
  have h₁ : factor m y ≤ stride n m :=
    Nat.succ_le_succ (Nat.mul_le_mul (Nat.le_succ _) hy)
  have h₂ : norm y < stride n m :=
    hy.trans_lt (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  apply h.trans_lt
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ (show norm v + 1 ≤ _ from hv))
  rw [Nat.mul_succ]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ h₁) h₂

structure Prefix (m j : ℕ) (w v r : Weight n) : Prop where
  pending : (active r).card + j ≤ n
  residual : norm r ≤ norm w
  size : norm v < stride n m ^ j
  correct : ∀ z, l1 z < 2*(m:ℤ)+1 →
    (signed w z < 0 ↔ signed v z < 0 ∨ signed v z = 0 ∧ signed r z < 0)

namespace Prefix

theorem start (m : ℕ) (w : Weight n) : Prefix m 0 w (fun _ => 0) w := by
  refine ⟨active_card _,le_rfl,?_,?_⟩
  · rw [norm_zero,pow_zero]
    exact Nat.zero_lt_one
  · intro z _
    simp [signed_zero]

theorem advance (h : Prefix m j w v r) (hr : 0 < norm r) (a : ApproxAt m r) :
    Prefix m (j+1) w (adjust m v a.y) a.residual := by
  refine ⟨?_,?_,adjust_bound h.size a.bounded,?_⟩
  · have := h.pending
    have := a.drops hr
    omega
  · exact ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt
      (a.smaller hr)).le.trans h.residual
  · intro z hz
    have hh : (signed a.y z).natAbs < factor m a.y := Nat.lt_succ_of_le (short_bound _ _ hz)
    rw [h.correct z hz,adjust_signed,lex hh,lex_zero hh,a.lex_rule hr z hz]
    tauto

theorem wait (h : Prefix m j w v r) (hj : j < n) (hr : ¬ 0 < norm r) :
    Prefix m (j+1) w v r := by
  refine ⟨?_,h.residual,h.size.trans_le
    (Nat.pow_le_pow_right (stride_pos ..) (Nat.le_succ _)),h.correct⟩
  simpa [eq_zero (Nat.eq_zero_of_not_pos hr),active] using (show j+1 ≤ n from hj)

theorem finish (h : Prefix m n w v r) : Preserves w v m ∧ narrow (spanAll n m) v := by
  have hz : r = fun _ => 0 := by
    have he := h.pending
    funext i
    by_contra hn
    have hc := Finset.card_pos.mpr (show (active r).Nonempty from
      ⟨i,(mem_active ..).mpr hn⟩)
    omega
  refine ⟨?_,fun i => (le_norm _ i).trans_lt (h.size.trans_le (stride_total le_rfl))⟩
  intro z hu
  rw [h.correct z hu,hz,signed_zero]
  simp

end Prefix
end RCost.Strong

end

/-
The charged compression loop. Its only remaining subroutine is the
bounded triangular short-vector primitive. None of its loop lengths
or array lengths depend on the input bit length.
-/

noncomputable section
namespace RCost.Strong
open UCost WScaling WScaling.Compress
open Cost (Val nb ib)

variable {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ} {n m j : X → ℕ}
    {w v r : (x : X) → Weight (n x)}

def Holds {K : Type} {n : ℕ} (m j : ℕ) (w : Weight n) (z : Val K) :=
  ∃ v r, z = .pair (vector K v) (vector K r) ∧ Prefix m j w v r

theorem store (hn : N E n) (hv : UCost.RCost.Access E v) (hr : UCost.RCost.Access E r)
    (hh : ∀ x, Prefix (m x) (j x) (w x) (v x) (r x)) :
    HasRun E (fun x => Holds (m x) (j x) (w x)) :=
  ⟨_,(hv.array hn).pair (hr.array hn),fun x => ⟨v x,r x,rfl,hh x⟩⟩

theorem load {z : (x : X) → Val (S.K (χ x))} (h : P E z) (hh : ∀ x, Holds (m x) (j x) (w x) (z x)) :
    ∃ v r : (x : X) → Weight (n x), UCost.RCost.Access E v ∧ UCost.RCost.Access E r ∧
      ∀ x, Prefix (m x) (j x) (w x) (v x) (r x) := by
  choose v r hv hr using hh
  have hz := h.congr hv
  exact ⟨v,r,vector_access hz.fst,vector_access hz.snd,hr⟩

theorem adjusting (hn : N E n) (hm : N E m) (hv : UCost.RCost.Access E v) (hr : UCost.RCost.Access E r) :
    UCost.RCost.Access E (fun x => adjust (m x) (v x) (r x)) := by
  have h : I E (fun x => (factor (m x) (r x) : ℤ)) :=
    ((((I.const 2).mul hm.cast).mul (hr.maximum hn)).add (.const 1)).congr
      fun _ => by simp [factor]
  intro Y σ D e i hi
  exact ((h.comp e).mul (hv e i hi)).add (hr e i hi)

theorem ShortMachine.tick (h : ShortMachine S) (hn : N E n) (hm : N E m)
    (hj : ∀ x, j x < n x) (hv : UCost.RCost.Access E v) (hr : UCost.RCost.Access E r)
    (hh : ∀ x, Prefix (m x) (j x) (w x) (v x) (r x)) :
    HasRun E (fun x => Holds (m x) (j x+1) (w x)) := by
  have ht : B E (fun x => 0 < norm (r x)) :=
    ((I.const 0).lt (hr.maximum hn)).congr fun _ => by simp
  apply HasRun.split ht
  · intro Y σ D e hp
    obtain ⟨a,ha,hb⟩ := ShortMachine.approximate h (hn.comp e) (hm.comp e) (hr.comp e) hp
    exact store (hn.comp e) (adjusting (v := fun y => v (σ y)) (r := fun y => (a y).y)
      (hn.comp e) (hm.comp e) (hv.comp e) ha) hb
      (fun y => (hh _).advance (hp y) (a y))
  · intro Y σ D e hp
    exact store (hn.comp e) (hv.comp e) (hr.comp e) (fun y => (hh _).wait (hj _) (hp y))

theorem compress (h : ShortMachine S) (hn : N E n) (hm : N E m) (hw : UCost.RCost.Access E w) :
    ∃ v : (x : X) → Weight (n x), UCost.RCost.Access E v ∧
      ∀ x, Preserves (w x) (v x) (m x) ∧ narrow (spanAll (n x) (m x)) (v x) := by
  have hc : HasRun E (fun x => Holds (m x) (n x) (w x)) := by
    apply P.iterate hn (fun x i => Holds (m x) i (w x))
    · exact store hn (UCost.RCost.Access.zero n) hw fun x => Prefix.start (m x) (w x)
    · obtain ⟨b,hb,hu⟩ := hw.uniform hn.small
      have hL := hn.small.nb.bits
      have hR := (spanAll_cost hn hm).small.bits
      refine ⟨_,(hL.max (hR.add (.const 2))).max (hL.max (hb.add (.const 2))),?_⟩
      rintro x i hi z ⟨v,r,rfl,hv⟩
      exact max_le_max (vector_height (S.H (χ x)) (fun t =>
        (le_norm v t).trans_lt (hv.size.trans_le (stride_total hi))))
        (vector_height (S.H (χ x)) (fun t =>
          (le_norm r t).trans_lt (hv.residual.trans_lt (narrow_norm (hu x)))))
    · intro Y σ D e i _ hj z hz hh
      obtain ⟨v,r,hv,hr,hp⟩ := load hz hh
      exact ShortMachine.tick h (hn.comp e) (hm.comp e) hj hv hr hp
  obtain ⟨z,hz,hh⟩ := hc
  obtain ⟨v,r,hv,_,hp⟩ := load hz hh
  exact ⟨v,hv,fun x => (hp x).finish⟩

end RCost.Strong

end

/-
Inputs for the strongly polynomial algorithm do not contain a weight
header. They consist of the two dimensions and the three dense arrays.
The length of the raw weights is used only in the peak estimate.
-/

noncomputable section
namespace RCost.Strong
open UCost WScaling WScaling.Polynomial
open Cost (Val nb ib)

variable {K : Type} [Field K] {d : ℕ}
    {S : Spec} {X : Type} {χ : X → S.I} {E : Env S χ}
    {n b : X → ℕ} {w : (x : X) → Weight (n x)}

def input (x : Raw d K) : Val K :=
  .pair (.nat x.n) (.pair (.nat x.m) (.pair (vector K x.w)
    (.pair (Raw.matrix x.C) (.vec x.n fun i => Raw.matrix (x.A i)))))

theorem input_le (H : K → ℕ) (x : Raw d K) :
    (input x).height H ≤ x.bits H + 2 := by
  have ht : (input x).height H ≤ x.encode.height H := by
    unfold input Raw.encode vector
    simp only [Val.height]
    omega
  exact ht.trans (x.encode_height H)

theorem header_cost (hn : N E n) (hw : UCost.RCost.Access E w) (hb : N E b)
    (h : ∀ x, narrow (b x) (w x)) : N E (fun x => nb (norm (w x))) := by
  let f x (i : Fin (b x+1)) := norm (w x) < 2^(i.val+1)
  have ht : N E (fun x => first (b x+1) (f x)) := by
    apply N.first (hb.add (.const 1))
    intro Y σ D e i hi
    exact (((hw.maximum hn).comp e).lt (UCost.RCost.place_cost (hi.add (.const 1)))).congr fun y => by
      rw [place_eq]
      exact Int.ofNat_lt
  apply (ht.add (.const 1)).congr
  intro x
  have h1 := nb_of_le (narrow_norm (h x)).le
  have h2 : 1 ≤ nb (norm (w x)) := by unfold nb; omega
  let a : Fin (b x+1) := ⟨nb (norm (w x)) - 1,by omega⟩
  have ha : f x a := by
    simp only [f,a,Nat.sub_add_cancel h2]
    exact lt_two_nb _
  have hm := first_min a ha
  have hu : norm (w x) < 2^(first (b x+1) (f x)+1) := first_ok (hm.trans_lt a.isLt)
  have hl := nb_of_lt hu (Nat.succ_pos _)
  dsimp only [a] at hm
  omega

def reweight (x : Raw d K) (v : Weight x.n) : Raw d K := {x with w := v}

end RCost.Strong

end
