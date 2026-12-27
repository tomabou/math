import WeightedMatching.Scale.Iteration

/-!
付録 A.2. WM.Scale が定義する問い合わせと更新をそのまま使い、
整数供給を共通の U で割った比較解についてポテンシャルを解析する。
対数、比較解、最適価格は計算では用いない。
-/
namespace GM.Fractional
open WM.Scale Finset
noncomputable section

variable {ι P : Type} {G : System ι P} {E H : Finset ι}
  {S T : State ι} {x w : Vec ι} {opt : P} {q : Query P}

/-- (10). At a nonzero coordinate the witness has size at least M⁻². -/
structure Certificate (G : System ι P) (M : ℝ) (x : Vec ι) (p : P) : Prop where
  box : ∀ i ∈ G.edges, 0 ≤ x i ∧ x i ≤ 1
  gap : ∀ i ∈ G.edges, x i ≠ 0 → 1 ≤ M^2 * x i
  balance : ∀ z, dot G.edges x (G.B z) = G.demand z
  nonneg : ∀ i ∈ G.edges, 0 ≤ G.res p i
  tight : ∀ i ∈ G.edges, x i ≠ 0 → G.res p i = 0

def Keeps (G : System ι P) (x : Vec ι) (E : Finset ι) :=
  ∀ i ∈ G.edges, x i ≠ 0 → i ∈ E

variable {M K : ℝ}

theorem Certificate.on_live (c : Certificate G M x opt)
    (s : E ⊆ G.edges) (a : Keeps G x E) (p : P) :
    dot E x (G.B p) = G.demand p := by
  rw [← c.balance p]
  apply sum_subset s
  intro i hi hn
  rw [show x i = 0 by exact by_contra fun h => hn (a i hi h), zero_mul]

theorem Certificate.gain (c : Certificate G M x opt)
    (s : E ⊆ G.edges) (a : Keeps G x E) (w : Vec ι) (p : P) :
    G.gain E w p = dot E (fun i => x i - w i) (G.B p) := by
  rw [dot_sub_left, c.on_live s a]
  rfl

theorem Certificate.residual (c : Certificate G M x opt)
    (s : E ⊆ G.edges) (w : Vec ι) :
    dot E (fun i => w i - x i) (G.res opt) = WM.Scale.norm E w (G.res opt) := by
  refine sum_congr rfl fun i hi => ?_
  rw [abs_of_nonneg (c.nonneg i (s hi))]
  by_cases h : x i = 0
  · simp [h]
  · rw [c.tight i (s hi) h, mul_zero, mul_zero]

theorem direction (c : Certificate G M x opt) (a : Keeps G x S.live)
    (v : Valid G M K S) (ans : Answer G K S q)
    (hm : 0 < M) (hk : 1 ≤ K) (hg : 0 < q.gamma) :
    7/8 * eta K * delta K ≤ dot S.live (fun i => S.u i - x i) (target G K S q) := by
  unfold target
  split
  · rename_i hd
    have rel := (abs_le.mp (dot_rel v.rel (G.B q.d))).2
    have hi := mul_le_mul_of_nonneg_left ans.cut.upper (eps_pos hk).le
    have h : 7/8 * delta K * q.J ≤ -dot S.live (fun i => S.u i - x i) (G.B q.d) := by
      rw [c.gain v.sub a, dot_sub_left] at hd
      rw [dot_sub_left] at rel ⊢
      unfold eps at hi rel
      linarith only [hi, rel, hd]
    have hj := ans.cut.pos
    rw [dot_scale, neg_mul, ← mul_neg]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (div_pos (eta_pos hk) hj).le)
    exact le_of_eq (by field_simp)
  · rename_i hd
    obtain ⟨z, hz⟩ := G.diff opt q.p
    have eq : G.B z = fun i => G.res q.p i - G.res opt i := by
      funext i
      unfold System.res
      rw [hz]
      ring
    have hw := v.nonneg hm
    have normz : WM.Scale.norm S.live S.w (G.B z) ≤
        WM.Scale.norm S.live S.w (G.res opt) + q.gamma := by
      rw [eq, add_comm]
      exact (WM.Scale.norm_sub hw _ _).trans (add_le_add_right ans.price.upper _)
    have gain := ans.cut.small hk hw (lt_of_not_ge hd) z
    have bound := scale_gain hk (ans.price.nonneg hw) (ans.price.approx opt)
      (gain.trans (mul_le_mul_of_nonneg_left normz (mul_nonneg (by linarith) (delta_pos hk).le)))
    have rel := (abs_le.mp (dot_rel v.rel (G.res q.p))).1
    have hi := mul_le_mul_of_nonneg_left ans.price.upper (eps_pos hk).le
    have h : 7/8 * delta K * q.gamma ≤ dot S.live (fun i => S.u i - x i) (G.res q.p) := by
      rw [← c.residual v.sub, c.gain v.sub a, eq, dot_sub_right,
        dot_sub_left, dot_sub_left, dot_sub_left] at bound
      rw [dot_sub_left] at rel ⊢
      linarith only [bound,rel,hi]
    rw [dot_scale]
    apply le_trans _ (mul_le_mul_of_nonneg_left h (div_pos (eta_pos hk) hg).le)
    exact le_of_eq (by field_simp)

def term (x s : Vec ι) (i : ι) := potential (s i) - x i * s i

def energy (E : Finset ι) (x s : Vec ι) := ∑ i ∈ E, term x s i

theorem progress (c : Certificate G M x opt) (a : Keeps G x S.live)
    (v : Valid G M K S) (h : Step G M K S T q H)
    (hm : 65536 ≤ M) (hk : 1 ≤ K) (hkm : K ≤ M) :
    eta K * delta K / 2 ≤ energy G.edges x T.s - energy G.edges x S.s := by
  have scaled := h.scaled v hm hk hkm
  have bound : ∀ i ∈ S.live, |S.u i - x i| ≤ 5 := by
    intro i hi
    obtain ⟨lo,up⟩ := c.box i (v.sub hi)
    unfold State.u
    rw [abs_le]
    constructor <;> linarith [slope_pos (S.s i),slope_le (S.s i)]
  have loss := (abs_le.mp ((dot_const_bound bound
    (fun i => change S T i - target G K S q i)).trans
      (mul_le_mul_of_nonneg_left h.error (by norm_num : (0:ℝ) ≤ 5)))).1
  rw [dot_sub_right] at loss
  have linear : 7/8 * eta K * delta K - 5 * tol M ≤
      dot S.live (fun i => S.u i - x i) (change S T) := by
    linarith only [loss,direction c a v h.answer (by linarith) hk h.positive]
  have nn : ∀ i ∈ S.live, 0 ≤ S.u i * |change S T i| :=
    fun _ _ => mul_nonneg (slope_pos _).le (abs_nonneg _)
  have quad := (sum_sq_le_sq_sum_of_nonneg nn).trans
    (pow_le_pow_left₀ (sum_nonneg nn) scaled 2)
  apply le_trans (progress_lower hm hk hkm)
  apply le_trans (sub_le_sub linear (mul_le_mul_of_nonneg_left quad (by norm_num : (0:ℝ) ≤ 2)))
  unfold dot energy
  rw [Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  have fr : ∀ i ∈ G.edges, i ∉ S.live → term x T.s i - term x S.s i = 0 := by
    intro i _ hi
    simp only [term,h.frozen i hi,sub_self]
  rw [← sum_subset v.sub fr]
  refine sum_le_sum fun i hi => ?_
  have hp := potential_step (t := S.s i) (r := change S T i) (scaled_coord hk scaled hi)
  rw [show S.s i + change S T i = T.s i by unfold change; ring] at hp
  unfold term State.u change
  unfold change at hp
  linarith only [hp]


section Finite

variable {l m k j : ℕ} {s : Vec ι}

theorem upper (b : Setup G l m k) (c : Certificate G m x opt)
    (hs : ∀ i ∈ G.edges, s i ≤ 5*(m:ℝ)^4) :
    ∀ i ∈ G.edges, term x s i ≤ 7 * (l:ℝ) := by
  intro i hi
  obtain ⟨lo,up⟩ := c.box i hi
  unfold term
  rcases le_total 0 (s i) with h|h
  · exact (sub_le_self _ (mul_nonneg lo h)).trans (potential_upper b.large b.sizeR (hs i hi))
  · have hh := mul_le_mul_of_nonpos_right up h
    linarith only [hh, potential_minus (s i), show 0 ≤ (l:ℝ) by positivity]

theorem safe (b : Setup G l m k) (c : Certificate G m x opt)
    (hs : ∀ i ∈ G.edges, s i ≤ 5*(m:ℝ)^4) (he : -(m:ℝ) ≤ energy G.edges x s)
    (i : ι) (hi : i ∈ G.edges) (hx : x i ≠ 0) : s i ≤ (m:ℝ)^4 := by
  have single := single_le_sum (f := fun e => 7 * (l:ℝ) - term x s e)
    (fun e h => sub_nonneg.mpr (upper b c hs e h)) hi
  rw [sum_sub_distrib, Finset.sum_const,nsmul_eq_mul] at single
  have limit := mul_le_mul_of_nonneg_right b.cardR (show 0 ≤ 7 * (l:ℝ) by positivity)
  have pay : 7 * (l:ℝ) - (m:ℝ)^2 < term x s i := by
    unfold energy at he
    linarith only [single,limit,he,b.gap]
  have cost : x i * s i < (m:ℝ)^2 := by
    unfold term at pay
    linarith only [pay, potential_upper b.large b.sizeR (hs i hi)]
  have cap := mul_le_mul_of_nonneg_left (c.gap i hi hx) (sq_nonneg (m:ℝ))
  by_contra! hg
  have h1 := mul_le_mul_of_nonneg_left hg.le (c.box i hi).1
  linarith only [h1,cost,cap]

variable [DecidableEq ι]

theorem invariant (b : Setup G l m k) (c : Certificate G m x opt) (r : Reach G m k j S) :
    Keeps G x S.live ∧ -(m:ℝ) + j*(eta k*delta k/2) ≤ energy G.edges x S.s := by
  induction r with
  | start =>
    refine ⟨fun _ hi _ => hi, ?_⟩
    have hle := sum_le_card_nsmul G.edges x (1:ℝ) (fun i hi => (c.box i hi).2)
    rw [nsmul_eq_mul, mul_one] at hle
    simpa only [State.start, energy, term, potential_one, zero_sub, mul_one,
      Finset.sum_neg_distrib, Nat.cast_zero, zero_mul, add_zero] using neg_le_neg (hle.trans b.cardR)
  | @next j S T q H prev st ih =>
    have inc := progress c ih.1 (prev.invariant b).valid st b.largeR b.oneR b.capR
    have fresh : -(m:ℝ) + ↑(j+1)*(eta k*delta k/2) ≤ energy G.edges x T.s := by
      push_cast
      linarith only [inc,ih.2]
    have lo : -(m:ℝ) ≤ energy G.edges x T.s := by
      apply le_trans _ fresh
      have hη := eta_pos b.oneR
      have hδ := delta_pos b.oneR
      exact le_add_of_nonneg_right (by positivity)
    have bounds := ((Reach.next prev st).invariant b).box
    refine ⟨?_,fresh⟩
    intro i hi hn
    exact (st.survivors i).mpr ⟨ih.1 i hi hn, Or.inr (safe b c bounds lo i hi hn)⟩

theorem iterations (b : Setup G l m k) (c : Certificate G m x opt) (r : Reach G m k j S) :
    j < stopBound l m k := by
  have us := sum_le_card_nsmul _ _ _ (upper b c (r.invariant b).box)
  rw [nsmul_eq_mul] at us
  have hi : (j:ℝ)*(eta k*delta k/2) ≤ (m:ℝ)*(1+7*l) := by
    have ener := (invariant b c r).2.trans
      (us.trans (mul_le_mul_of_nonneg_right b.cardR (by positivity)))
    linarith only [ener]
  have pos : (0:ℝ) < k := by linarith [b.oneR]
  have recp : (eta k*delta k/2)*(2^15*(k:ℝ)^4) = 1 := by
    unfold eta delta
    field_simp
    ring
  have lim : (j:ℝ) ≤ 2^15*(k:ℝ)^4*m*(1+7*l) := by
    have hh := mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ 2^15*(k:ℝ)^4)
    rw [mul_assoc, recp, mul_one] at hh
    linarith only [hh]
  have hn : j ≤ 2^15*k^4*m*(1+7*l) := by exact_mod_cast lim
  unfold stopBound
  omega

end Finite

end
end GM.Fractional
