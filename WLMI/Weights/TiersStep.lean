import WLMI.Weights.Tiers

/-! # Bounds for the square changes of coordinates and the rounded instance -/
noncomputable section
namespace WLMI.Flag.Tiers
open Gauss LV Rapid

abbrev Sharp := MM.Family 1000 1000 1000 (1000+1000+251)
def samples (J : ℕ) := 200*(J+4)
def scaleF (F : Sharp) := 2*(F.rate*F.base^2251)
def scaleD (M : MM.Shapes) (S : MM.Square) := 1000+440000*MM.sqFactor S+coefficient M
def scale (F : Sharp) (M : MM.Shapes) (S : MM.Square) :=
  100000000000000*(1+scaleF F+scaleD M S)

variable {K : Type} [Field K] [DecidableEq K] {u n J d k W : ℕ}
  (F : Sharp) (M : MM.Shapes) (S : MM.Square)

set_option exponentiation.threshold 3500 in
theorem stretch_cost (hn : 0 < n) (hu : n ≤ u^10) :
    Gauss.stretch (a:=1000) (d:=251) F (2*n) ≤ scaleF F*u^3 := by
  have hr : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  apply le_of_pow_le_pow_left₀ (by decide : (1000:ℕ) ≠ 0) (Nat.zero_le _)
  refine (stretch_bound (a:=1000) (d:=251) F (by decide) (by omega : 0 < 2*n)).trans ?_
  calc
    _ ≤ (F.rate*F.base^2251)^1000 * (2*u^10)^251 := by gcongr
    _ ≤ _ := by
      unfold scaleF
      rw [mul_comm 2 (F.rate*_),(mul_assoc (F.rate*_) 2),mul_pow (F.rate*F.base^2251) (2*u^3)]
      apply Nat.mul_le_mul_left
      rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
        (Nat.pow_le_pow_right hr (by decide))

def glassTime (n J u : ℕ) := 100000*(1+scaleF F)*(J+4)*n^2*u^3

def glass (hn : 0 < n) (hu : n ≤ u^10) (hj : n ≤ 2^J) :
    Glass K n (glassTime F n J u) := by
  let L := Gauss.stretch (a:=1000) (d:=251) F (2*n)
  let P : Scheme K (2*n) L := scheme F (by decide) _
  apply Model.Build.limit (normalizeCode (eliminate P hn le_rfl le_rfl)
    (Fast.wide P hn (show n ≤ n+n by omega)))
  have h1 : Nat.clog 2 n ≤ J := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hj
  have h2 : L ≤ scaleF F*u^3 := stretch_cost F hn hu
  have hp : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have h3 : 1 ≤ u^3 := one_le_pow₀ hp
  calc
    _ ≤ 3000*(2*n)^2+(1000+4*(4000+24*(scaleF F*u^3)))*(J+4)*n*n+
        (1200+2*(scaleF F*u^3))*(n+n)*n := by
      unfold Gauss.bound Gauss.level
      gcongr <;> omega
    _ ≤ _ := by
      have hh : n^2 ≤ (J+4)*n^2*u^3 := by
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < J+4)).trans (Nat.le_mul_of_pos_right _ h3)
      have ha := Nat.mul_le_mul_left ((J+4)*n^2) h3
      unfold glassTime
      ring_nf at ha hh ⊢; omega

theorem digit_step (hn : 0 < n) (l : ℕ) :
    unitCost M (n+n) n (normalization S (n+n) n) (depth (n+n)) l (bins (n+n))+2 ≤
      scaleD M S * volume (n+n) n (depth (n+n)) l (bins (n+n)) := by
  let V := volume (n+n) n (depth (n+n)) l (bins (n+n))
  have hb : small (n+n) n ≤ V := volume_small
  have hc : (n+n)*n ≤ V := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (mul_all hn)
  have hd := Nat.le_mul_of_pos_right (n+n) hn
  have he : normalization S (n+n) n ≤ 440000*MM.sqFactor S*V :=
    (normal_le S hn).trans (Nat.mul_le_mul_left _ hb)
  have hg : bill M (n+n) n (depth (n+n)) l (bins (n+n)) (5*n) ≤ coefficient M*V :=
    bill_time M hn (by omega)
  change _ ≤ scaleD M S * V
  unfold unitCost scaleD; ring_nf at he hg ⊢; omega

theorem root_small (hu : n ≤ u^10) (hp : 0 < u) : MM.root n ≤ 2*u^5 := by
  have h1 : Nat.sqrt n ≤ u^5 := by
    have := Nat.sqrt_le_sqrt hu
    rw [show u^10 = (u^5)^2 by ring,sq,Nat.sqrt_eq] at this
    exact this
  have : 1 ≤ u^5 := one_le_pow₀ hp
  unfold MM.root; omega

theorem logs_small (hj : n+n+n ≤ 2^J) :
    bins (n+n) ≤ J+2 ∧ logR n ≤ J :=
  ⟨bins_le (by omega),(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)⟩

theorem volume_bound (hu : n ≤ u^10) (hp : 0 < u) (hj : n+n+n ≤ 2^J) :
    volume (n+n) n (depth (n+n)) (samples J) (bins (n+n)) ≤
      2000*n*u^15*(J+4)^5 := by
  obtain ⟨hb,hc⟩ := logs_small hj
  unfold volume Half.logs depth samples
  calc
    _ ≤ (n+n)*u^10*(2*u^5)*((2*(J+4))*(201*(J+4))*(J+4)^2)*(J+4) := by
      gcongr (n+n)*?_*?_* (?_*?_*?_^2)*?_ <;> first | exact root_small hu hp | omega
    _ ≤ _ := by ring_nf; omega

end WLMI.Flag.Tiers
end

/-! # Union bounds for all levels, including adaptive choices -/
noncomputable section
namespace WLMI.Flag.Tiers
open Rapid

variable {n J d k v : ℕ}

def risk (J d : ℕ) := 2^((20+6*d)*(J+4))

theorem risk_mono (J d : ℕ) : risk J 0 ≤ risk J d := by
  unfold risk
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))

theorem digits_le (J : ℕ) : digits J + 1 ≤ 120*(J+4)^2 := by
  unfold digits stride; ring_nf; omega

theorem m_exp (v : ℕ) : v+1 ≤ 2^v := by
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ]; omega

theorem digit_fail (hn : 0 < n) (hj : n+n+n ≤ 2^J) :
    riskDigits n (digits J) ≤ risk J 0 := by
  have ha := digit_risk hn (show n ≤ n+n by omega)
    (show n+n ≤ Rapid.length (n+n) by have := length_ge (n+n); omega)
  have hb := (logs_small hj).1
  have hc : Rapid.length (n+n) ≤ 2^(2*(J+4)) := (length_le _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold depth; omega))
  have hd : J+4 ≤ 2^(J+4) := (Nat.le_succ _).trans (m_exp _)
  have he : 128 ≤ (2:ℕ)^(2*(J+4)) := by
    exact (show 128 ≤ (2:ℕ)^7 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (120*(J+4)^2)*(128*(Rapid.length (n+n))^4) := Nat.mul_le_mul (digits_le _) ha
    _ ≤ (2^(2*(J+4))*(2^(J+4))^2)*(2^(2*(J+4))*(2^(2*(J+4)))^4) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd _))
        (Nat.mul_le_mul he (Nat.pow_le_pow_left hc _))
    _ ≤ _ := by
      unfold risk
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem lift_fail (hj : n+n+n ≤ 2^J) : liftRisk n ≤ risk J 0 := by
  have ha : n+1 ≤ 2^(J+4) := by rw [pow_add]; have := m_exp J; norm_num; omega
  calc
    _ ≤ 2^6*(2^(J+4))^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ha _)
    _ ≤ _ := by
      unfold risk; rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem rounds_le (hn : 0 < n) (hk : k ≤ n) :
    rounds n J k*(k+1) ≤ 2*n*(J+1) := by
  unfold rounds
  rw [Nat.add_mul,one_mul]
  have := Nat.div_mul_le_self (2*n*J) (k+1)
  rw [mul_add (2*n)]; omega

theorem rounds_risk (hn : 0 < n) (hk : k ≤ n) (hj : n+n+n ≤ 2^J) :
    rounds n J k ≤ 2^(3*(J+4)) := by
  have hs := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans (rounds_le (J:=J) hn hk)
  have hh : n ≤ 2^(J+4) := le_trans (b:=2^J) (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  have hl : J+1 ≤ 2^(J+4) := by have := m_exp (J+4); omega
  calc
    _ ≤ 2*2^(J+4)*2^(J+4) := hs.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) hl)
    _ ≤ _ := by
      rw [show 2*2^(J+4)*2^(J+4) = 2^(1+(J+4)+(J+4)) by rw [pow_add 2 (1+(J+4)),pow_add 2 1,pow_one]]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem risk_step (hn : 0 < n) (hk : k ≤ n) (hj : n+n+n ≤ 2^J) :
    rounds n J k * (5*risk J d) ≤ risk J (d+1) := by
  refine (Nat.mul_le_mul (rounds_risk hn hk hj)
    (Nat.mul_le_mul_right _ (by decide : 5 ≤ (2:ℕ)^3))).trans ?_
  unfold risk
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  ring_nf; omega

theorem sample_large (hj : n+n+n ≤ 2^J) : n+n < 2^samples J := by
  have h : 2^J < (2:ℕ)^(samples J) :=
    Nat.pow_lt_pow_right (by decide) (by unfold samples; omega)
  omega

end WLMI.Flag.Tiers
end

/-! # A common allowance for one paired element and its verification data -/
noncomputable section
namespace WLMI.Flag.Tiers
open LV Rapid
variable {K : Type} [Field K] [DecidableEq K] {u n J d k W V : ℕ}
  {F : Sharp} {M : MM.Shapes} {S : MM.Square}

structure Pool (F : Sharp) (M : MM.Shapes) (S : MM.Square) (n J u V W : ℕ) : Prop where
  positive : 0 < n
  small : n ≤ u^10
  logarithm : n+n+n ≤ 2^J
  funded : u^15 ≤ V
  money : scale F M S*(J+4)^7*V ≤ W

theorem Pool.base (h : Pool F M S n J u V W) : 0 < u ∧ n ≤ V ∧ 0 < J := by
  have ha := h.positive
  have hb := h.small
  have hp : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hb; omega)
  have hj := h.logarithm
  exact ⟨hp, hb.trans ((Nat.pow_le_pow_right hp (by decide : 10 ≤ 15)).trans h.funded),
    Nat.pos_of_ne_zero (by rintro rfl; norm_num at hj; omega)⟩

theorem Pool.cheaper {s : ℕ} (h : Pool F M S n J u V W) (hs : 0 < s) (hn : s ≤ n) :
    Pool F M S s J u V W :=
  ⟨hs,hn.trans h.small,by have := h.logarithm; omega,h.funded,h.money⟩

theorem Pool.budget (h : Pool F M S n J u V W) :
    V ≤ W ∧ (J+4) ≤ W ∧ 0 < W := by
  have hp := h.positive
  have hn := h.base.2.1
  have hb : 0 < scale F M S := by unfold scale; positivity
  have ht := (Nat.le_mul_of_pos_left _ (show 0 < scale F M S*(J+4)^7 by positivity)).trans h.money
  have hl : J+4 ≤ (J+4)^7 := le_self_pow₀ (by omega) (by decide)
  have hh := hl.trans ((Nat.le_mul_of_pos_left _ hb).trans
    (Nat.le_mul_of_pos_right _ (by omega : 0 < V)))
  exact ⟨ht,hh.trans h.money,by omega⟩

theorem Pool.checkout (h : Pool F M S n J u V W) :
    40*(n+n)*(bins (n+n)+1)*(samples J+1) ≤ W ∧ liftTape n (samples J) ≤ W := by
  have hb := (logs_small h.logarithm).1
  have hn := h.base.2.1
  have hl : bins (n+n)+1 ≤ J+4 := by omega
  have hs : samples J+1 ≤ 201*(J+4) := by unfold samples; omega
  have hp := h.positive
  have hm : 100000*(J+4)^2*V ≤ W := by
    refine le_trans ?_ h.money
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by unfold scale; omega)
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have hd := Nat.mul_le_mul (Nat.mul_le_mul (show 40*(n+n) ≤ 80*V by omega) hl) hs
  have he := Nat.mul_le_mul (show 10*(n+1) ≤ 20*V*(J+4) by ring_nf; omega) hs
  unfold liftTape; ring_nf at hd he hm ⊢; omega

theorem margin_limit (J d : ℕ) : (policy J d).margin ≤ 100*(J+4) :=
  Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem Pool.billing (h : Pool F M S n J u V W) (d : ℕ) :
    2+costDigits M S n (digits J) (samples J) (policy J d).margin+3 ≤ n*W := by
  have hn := h.positive
  have hu := h.base.1
  have hV := h.base.2.1
  have hb := (digit_step M S hn (samples J)).trans (Nat.mul_le_mul_left _
    ((volume_bound h.small hu h.logarithm).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h.funded))))
  have hi := Nat.mul_le_mul (digits_le J) hb
  have hm := Nat.mul_le_mul_left n h.money
  have hg := margin_limit J d
  have hd := digits_le J
  have hl : n^2 ≤ n*V := by rw [sq]; gcongr
  have hh0 := Nat.le_mul_of_pos_right n (by omega : 0 < V)
  have hh : 1 ≤ n*V := by exact Nat.mul_pos hn (by omega)
  have ht := Nat.mul_le_mul_left ((J+4)^2) hh
  unfold costDigits scale at *
  ring_nf at hi hm hg hd ht ⊢; omega

def Pool.digitCall (h : Pool F M S n J u V W) (hd : d ≤ 6) :
    CallBound n (samples J) (policy J d) (some (digits J)) (n*W) (risk J 0) W := by
  have hn := h.positive
  have hj := h.logarithm
  have ho := enough (show n ≤ 2^J by omega) hd
  refine ⟨fun _ => Flag.digits M S (policy J d) hn (digits J) _,?_,fun o => ?_⟩
  · together []
  refine ⟨⟨?_⟩,(digits_cost M S (policy J d) hn).trans h.checkout.1⟩
  intro z A w a s τ hz ht ha hw
  exact ((digits_ok (K:=o.El) M S hn ho (digits J)).run z A w a s τ hz ht ha hw).loosen
    (h.billing d) (digit_fail hn hj)

end WLMI.Flag.Tiers
end

/-! # Paying for the work outside the recursive call -/
noncomputable section
namespace WLMI.Flag.Tiers

variable {u n J d k W V t a c : ℕ} {F : Sharp} {M : MM.Shapes} {S : MM.Square}

def surcharge (n t J d : ℕ) := liftFee n (samples J) t (q J d) (10*(J+4))
def fixedPart (n t J d k : ℕ) := 40+returnFee n t+openingTime n J k+
  closingTime (policy J d) n t J (stride J)+2*surcharge n t J d+dispatchTime n J

theorem fixed_bound (hn : 0 < n) (hk : k ≤ n) :
    fixedPart n t J d k ≤ 1000000000000*(J+4)^3*n^2 + 10*t := by
  have hm := margin_limit J d
  have he : (policy J d).error = 10*(J+4) := rfl
  have hl := graph_le (J:=J) hk
  have h1 : n ≤ n^2 := le_self_pow₀ hn (by decide)
  have h2 : 1 ≤ n^2 := by omega
  have hh := Nat.mul_le_mul_left ((J+4)^3) h2
  have ha := Nat.mul_le_mul_left ((J+4)^3) h1
  unfold fixedPart returnFee openingTime closingTime finalFee endFee planFee
    surcharge liftFee q stride samples dispatchTime
  unfold graphTime at hl ⊢
  rw [he]
  ring_nf at hl hh ha ⊢
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 800000 in
theorem Pool.fixed (h : Pool F M S n J u V W) (hk : k ≤ n)
    (ht : n^2*u^3 ≤ (k+1)*V) :
    fixedPart n (glassTime F n J u) J d k ≤ (k+1)*W := by
  have hu : 1 ≤ u^3 := one_le_pow₀ h.base.1
  have hx : n^2 ≤ (k+1)*V := (Nat.le_mul_of_pos_right _ hu).trans ht
  have hh := Nat.mul_le_mul_left (1000000000000*(J+4)^3) hx
  have hc := Nat.mul_le_mul_left (100000*(1+scaleF F)*(J+4)) ht
  have hm := Nat.mul_le_mul_left (k+1) h.money
  refine (fixed_bound h.positive hk).trans ?_
  unfold glassTime
  unfold scale at hm
  have hg : 0 < J+4 := by omega
  generalize J+4 = z at hg hc hh hm ⊢
  have h1 := Nat.mul_le_mul_left ((k+1)*V) (Nat.pow_le_pow_right hg (by decide : 3 ≤ 7))
  have h2 := Nat.mul_le_mul_left ((k+1)*V) (show z ≤ z^7 from le_self_pow₀ hg (by decide))
  have h3 := Nat.mul_le_mul_left (scaleF F) h2
  have h4 := Nat.zero_le ((k+1)*V*z^7)
  have h5 := Nat.zero_le ((k+1)*V*z^7*scaleF F)
  have h6 := Nat.zero_le ((k+1)*V*z^7*scaleD M S)
  linarith only [hc,hh,hm,h1,h2,h3,h4,h5,h6]

def step (J W : ℕ) := 100000*(J+4)^2*W

theorem rank_bound (_hp : 0 < W)
    (ha : a ≤ openingTime n J k+surcharge n t J d+k*Ball.quota J*W)
    (ht : fixedPart n t J d k ≤ (k+1)*W) :
    perRank (returnFee n t) a (closingTime (policy J d) n t J (stride J))
      (surcharge n t J d+dispatchTime n J) W+20 ≤
      (k+1)*(2000*(J+4)*W) := by
  unfold fixedPart at ht
  unfold perRank
  unfold Ball.quota at ha
  ring_nf at ht ha ⊢; omega

theorem total (hn : 0 < n) (hk : k ≤ n) (hp : 0 < W)
    (ha : a ≤ openingTime n J k+surcharge n t J d+k*Ball.quota J*W)
    (ht : fixedPart n t J d k ≤ (k+1)*W) :
    callTime n J k (returnFee n t) a (closingTime (policy J d) n t J (stride J)) (n*W)
      (surcharge n t J d+dispatchTime n J) W ≤ n*step J W := by
  have hh := Nat.mul_le_mul_left (rounds n J k) (rank_bound hp ha ht)
  rw [← mul_assoc (rounds n J k) (k+1)] at hh
  have he := hh.trans (Nat.mul_le_mul_right _ (rounds_le hn hk))
  have hh' := Nat.le_mul_of_pos_right n hp
  unfold callTime perUnit step Ball.quota
  unfold perRank at he
  unfold perRank
  ring_nf at he hh' ⊢; omega

theorem total_tape (hn : 0 < n) (hk : k ≤ n) (hp : 0 < W)
    (hc : c ≤ k*Ball.quota J*W+W) :
    callTape n J k c (W+(J+1)*(2*W+1)+1) ≤ n*step J W := by
  have hh : c + (W+(J+1)*(2*W+1)+1) + 2 ≤ (k+1)*(2000*(J+4)*W) := by
    have := Nat.le_mul_of_pos_right J hp
    unfold Ball.quota at hc
    ring_nf at hc ⊢; omega
  have he := Nat.mul_le_mul_left (rounds n J k) hh
  rw [← mul_assoc (rounds n J k) (k+1)] at he
  have ht := he.trans (Nat.mul_le_mul_right _ (rounds_le hn hk))
  have hh' := Nat.le_mul_of_pos_right n hp
  unfold callTape step
  ring_nf at ht hh' ⊢; omega

end WLMI.Flag.Tiers
end

/-! # One level of the non-integral algorithm -/
noncomputable section
namespace WLMI.Flag.Tiers
open LV

variable {K : Type} [Field K] [DecidableEq K] {n J u V W k d s : ℕ}
  {F : Sharp} {M : MM.Shapes} {S : MM.Square}

def Solves (n J d W : ℕ) :=
  CallBound n (samples J) (policy J d) none (n*W) (risk J d) (n*W)

abbrev startSize (n k J : ℕ) := min n (k*Ball.quota J)

structure CanBegin (n J d k t W : ℕ) where
  a : ℕ
  b : ℕ
  c : ℕ
  opening : Opening n (samples J) (policy J (d+1)) k a b c
  time : a ≤ openingTime n J k+surcharge n t J (d+1)+k*Ball.quota J*W
  risk_le : b ≤ 2*risk J d
  tape : c ≤ k*Ball.quota J*W+W

def Pool.gl (h : Pool F M S n J u V W) : Glass K n (glassTime F n J u) :=
  glass F h.positive h.small (by have := h.logarithm; omega)

def Pool.ff (h : Pool F M S n J u V W) : Families K n J :=
  fun _ hb => fitter h.positive (by omega) h.logarithm h.base.2.2

mirror_code WLMI.Flag.Tiers.glass
mirror_code WLMI.Flag.Tiers.Pool.gl
mirror_code WLMI.Flag.Tiers.Pool.ff

def Pool.beginning (h : Pool F M S n J u V W) (hd : d+1 ≤ 6) (hk : k ≤ n)
    (hs : 0 < k → Solves (startSize n k J) J d W) :
    CanBegin n J d k (glassTime F n J u) W := by
  have hp := h.budget.2.2
  refine if he : k = 0 then ?_ else ?_
  · subst k
    exact ⟨_,_,_,base_opening (fun o => h.ff (K:=o.El) 0 hk) (by together []), by omega, by omega, by omega⟩
  have hj := h.logarithm
  have hf := fits (show n ≤ 2^J by omega) hd (show d < d+1 by omega)
  have hc := CallBound.lift (hs (by omega)) (fun o => h.gl (K:=o.El)) (by together []) h.positive (sample_large hj) hf
    (show startSize n k J ≤ n from min_le_left ..)
  refine ⟨_,_,_,opening_ok (fun o => h.ff (K:=o.El) k hk) (by together []) hc,?_,?_,?_⟩
  · change _+ (surcharge n (glassTime F n J u) J (d+1)+startSize n k J*W) ≤ _
    have := Nat.mul_le_mul_right W (min_le_right n (k*Ball.quota J))
    unfold startSize; omega
  · have := (lift_fail hj).trans (risk_mono J d); omega
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_right ..)) h.checkout.2

def Pool.respond (h : Pool F M S n J u V W) (hd : d+1 ≤ 6) :
    Adaptive n (samples J) (policy J (d+1)) (digits J)
      (surcharge n (glassTime F n J u) J (d+1)+dispatchTime n J)
      W (2*risk J d) ((J+1)*(2*W+1)) := by
  have hj := h.logarithm
  have hl : n ≤ 2^J := by omega
  have hf := fits hl hd (show 0 < d+1 by omega)
  apply adaptive h.positive hl
  intro s hs hn
  have hc := (h.cheaper hs hn).digitCall (by decide : 0 ≤ 6)
  have hi := hc.lift (fun o => h.gl (K:=o.El)) (by together []) h.positive (sample_large hj) hf hn
  exact hi.weaken le_rfl le_rfl (by have := lift_fail hj; have := risk_mono J d; omega)
    (by have := h.checkout.2; omega)

def Pool.proceed (h : Pool F M S n J u V W) (hd : d+1 ≤ 6) (hk : k ≤ n)
    (ht : n^2*u^3 ≤ (k+1)*V) (hs : 0 < k → Solves (startSize n k J) J d W) :
    Solves n J (d+1) (step J W) := by
  let z := h.beginning hd hk hs
  let hop := z.opening
  have ha := z.time
  have hb := z.risk_le
  have hc := z.tape
  have hj := h.logarithm
  have hn := h.positive
  have hp := h.budget.2.2
  have he := size (show n ≤ 2^J by omega) (d:=d+1) h.base.2.2
  have hcl := closing_ok (fun o => h.gl (K:=o.El)) (by together []) (fun o => h.ff (K:=o.El)) (by together []) he (h.digitCall hd) (h.respond hd) k
  apply (Flag.combine (fun o => h.gl (K:=o.El)) (by together []) (by omega) hop hcl).weaken
  · exact total hn hk hp ha (h.fixed hk ht)
  · exact (Nat.mul_le_mul_left _ (by have := risk_mono J d; omega)).trans (risk_step hn hk hj)
  · exact total_tape hn hk hp hc

end WLMI.Flag.Tiers
end
