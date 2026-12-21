import WLMI.Recursion.SkinLoop
import WLMI.Recursion.SkinDense

/-! # Simultaneous bounds in units of the twentieth root of the rank -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

def close (n r : ℕ) := n^10 ≤ r^11

structure Size (n r u J : ℕ) : Prop where
  pos : 0 < r
  big : r ≤ n
  rank : r ≤ u^20
  shape : close n r
  log : n+n+n ≤ 2^J

namespace Size
variable (h : Size n r u J)
include h

theorem length : 0 < n := h.pos.trans_le h.big
theorem unit : 0 < u := by
  have hh := h.pos.trans_le h.rank
  exact Nat.pos_of_ne_zero (by rintro rfl; simp at hh)
theorem index : 0 < J := by
  have hh := h.log; have := h.length
  by_contra! ht
  have : J=0 := by omega
  rw [this,pow_zero] at hh; omega
theorem digits : Nat.clog 2 n ≤ J ∧ logR r ≤ J := by
  have := h.log; have := h.big
  exact ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega),
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)⟩

theorem width : n ≤ u^22 := by
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
  exact h.shape.trans ((Nat.pow_le_pow_left h.rank 11).trans_eq (by ring))
theorem near : Spine.Near n r := by
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
  rw [pow_right_comm n,← pow_mul r]
  exact (Nat.pow_le_pow_left h.shape 9).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right h.pos (by decide))
theorem shrink (hs : r ≤ s) (he : s ≤ n) : Size s r u J :=
  ⟨h.pos,hs,h.rank,(Nat.pow_le_pow_left he _).trans h.shape,by have := h.log; omega⟩
end Size

def rate (F : Sharp) := 1+scaleF F
def L (F : Sharp) (n : ℕ) := Gauss.stretch (a:=1000) (d:=251) F (2*n)

set_option exponentiation.threshold 6400 in
theorem small (hp : 0 < s) (hu : s ≤ u^22) : L F s ≤ rate F*u^6 := by
  have hr : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have hh : L F s ≤ scaleF F*u^6 := by
    apply le_of_pow_le_pow_left₀ (by decide : (1000:ℕ) ≠ 0) (Nat.zero_le _)
    refine (stretch_bound (a:=1000) (d:=251) F (by decide) (by omega : 0 < 2*s)).trans ?_
    calc
      _ ≤ (F.rate*F.base^2251)^1000 * (2*u^22)^251 := by gcongr
      _ ≤ _ := by
        unfold scaleF
        rw [mul_comm 2 (F.rate*_),mul_assoc (F.rate*_) 2,mul_pow (F.rate*F.base^2251) (2*u^6)]
        apply Nat.mul_le_mul_left
        rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide))
          (Nat.pow_le_pow_right hr (by decide))
  exact hh.trans (Nat.mul_le_mul_right _ (by unfold rate; omega))

def aux (F : Sharp) (u : ℕ) := rate F*u^28
def block (F : Sharp) (s u : ℕ) := 2000*s*aux F u

theorem min_aux (hu : 0 < u) (hs : s ≤ u^22) : s ≤ aux F u :=
  hs.trans ((Nat.pow_le_pow_right hu (by decide : 22 ≤ 28)).trans
    (Nat.le_mul_of_pos_left _ (by unfold rate; omega)))

def product (hp : 0 < s) (hr : 0 < r) (hu : s ≤ u^22) (hR : r ≤ u^22) :
    MM.Product K s s r (block F s u) := by
  let B : Scheme K (2*s) (L F s) := Gauss.scheme F (by decide) _
  have hm := small F hp hu
  have hx : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have ha := min_aux F hx hu
  have hb := min_aux F hx hR
  have h₁ : s*L F s ≤ aux F u := (Nat.mul_le_mul hu hm).trans_eq (by unfold aux; ring)
  have h₂ : r*L F s ≤ aux F u := (Nat.mul_le_mul hR hm).trans_eq (by unfold aux; ring)
  have h₃ := Nat.mul_le_mul_left s ha
  have h₄ := Nat.mul_le_mul_left s hb
  have h₅ := Nat.mul_le_mul_left s h₁
  have h₆ := Nat.mul_le_mul_left s h₂
  have h₇ : s ≤ s*aux F u := Nat.le_mul_of_pos_right _ (hp.trans_le ha)
  by_cases he : s ≤ r
  · apply (MM.sandwich B hp he).limit
    unfold block; ring_nf at h₄ h₆ ⊢; omega
  · have he : r ≤ s := le_of_not_ge he
    apply (MM.padProduct le_rfl le_rfl he (B.products s hp (by omega))).limit
    unfold block; ring_nf at h₃ h₅ ⊢; omega

end WLMI.Skin.Local
end

/-! # Converting the bounds for normalization to bounds per pair -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

def squareTime (n J u : ℕ) := 100000*(1+rate F)*(J+4)*n^2*u^6

def regular (hn : 0 < n) (hu : n ≤ u^22) (hj : n ≤ 2^J) :
    Glass K n (squareTime F n J u) := by
  let L := Gauss.stretch (a:=1000) (d:=251) F (2*n)
  let P : Scheme K (2*n) L := scheme F (by decide) _
  apply Model.Build.limit (normalizeCode (eliminate P hn le_rfl le_rfl)
    (Fast.wide P hn (show n ≤ n+n by omega)))
  have h1 : Nat.clog 2 n ≤ J := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hj
  have h2 : L ≤ rate F*u^6 := small F hn hu
  have hp : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hu; omega)
  have h3 : 1 ≤ u^6 := one_le_pow₀ hp
  calc
    _ ≤ 3000*(2*n)^2+(1000+4*(4000+24*(rate F*u^6)))*(J+4)*n*n+
        (1200+2*(rate F*u^6))*(n+n)*n := by
      unfold Gauss.bound Gauss.level
      gcongr <;> omega
    _ ≤ _ := by
      have hh : n^2 ≤ (J+4)*n^2*u^6 := by
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < J+4)).trans (Nat.le_mul_of_pos_right _ h3)
      have ha := Nat.mul_le_mul_left ((J+4)*n^2) h3
      unfold squareTime
      ring_nf at ha hh ⊢; omega

def low (F : Sharp) (r : ℕ) := L F (r+r)
def price (F : Sharp) (n u J : ℕ) := n*aux F u*(J+4)^3
def purse (F : Sharp) (n u J : ℕ) := 1000000000000000*price F n u J

def nearKit (hr : 0 < r) (n : ℕ) : Kit K n r (baseTime (low F r) n r) :=
  kit (scheme F (by decide) _) (Fast.stretch_pos F _) hr n

def nearSelect (hr : 0 < r) (hn : 0 < n) :
    Copanel.Select K n r (baseTime (low F r) (n+r) r) :=
  Copanel.select (scheme F (by decide) _) (Fast.stretch_pos F _) hr hn

variable (h : Size n r u J)
include h

theorem short : low F r ≤ 8*rate F*u^6 := by
  have huv : r+r ≤ (2*u^2)^10 := by
    have := h.rank; ring_nf; omega
  have ha := stretch_cost F (by have := h.pos; omega : 0 < r+r) huv
  unfold low L rate
  ring_nf at ha ⊢; omega

theorem tree_time (hs : s ≤ n+r) :
    baseTime (low F r) s r ≤ 70000000*price F n u J := by
  have hn := h.length
  have hr := h.pos
  have hl := h.big
  have hg : logR r+1 ≤ (J+4)^3 :=
    le_trans (by have := h.digits.2; omega : logR r+1 ≤ J+4) (le_self_pow₀ (by omega) (by decide))
  unfold baseTime
  calc
    _ ≤ 1000000*(8*rate F*u^6)*(4*n)*(2*u^22)*((J+4)^3) := by
      have := h.width; have hh := short F h
      gcongr <;> omega
    _ ≤ _ := by unfold price aux; ring_nf; omega

theorem square_price :
    squareTime F n J u ≤ 200000*price F n u J := by
  have hh : 1+rate F ≤ 2*rate F := by unfold rate; omega
  have hc : J+4 ≤ (J+4)^3 := le_self_pow₀ (by omega) (by decide)
  unfold squareTime
  rw [sq]
  calc
    _ ≤ 100000*(2*rate F)*((J+4)^3)*(n*u^22)*u^6 := by have := h.width; gcongr
    _ = _ := by unfold price aux; ring

theorem budget : n*n*(J+4)^3 ≤ price F n u J ∧ n*aux F u ≤ price F n u J := by
  unfold price
  exact ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_aux F h.unit h.width)),
    Nat.le_mul_of_pos_right _ (by positivity)⟩

theorem plan_limit (d : ℕ) :
    100000*(n+1)^2 + 100*((policy J d).error+(policy J d).margin)+
      block F n u+squareTime F n J u+(J+1)*planFee n J (stride J) ≤ purse F n u J := by
  obtain ⟨ha,hb⟩ := budget F h
  have hc := square_price F h
  have hn : 1 ≤ n*n := Nat.mul_pos h.length h.length
  have hh := Nat.mul_le_mul_right ((J+4)^3) hn
  have hx := Nat.mul_le_mul_right ((J+4)^3) (Nat.le_mul_of_pos_right n h.length)
  have hm := margin_limit J d
  have he : (policy J d).error = 10*(J+4) := rfl
  unfold block planFee stride purse
  rw [he]
  ring_nf at ha hx hh ⊢; omega

def equipment (h : Size n r u J) (hk : k ≤ n) (l b d : ℕ) :
    Split.Tools K n r l (policy J d) k J (Tiers.digits J) (purse F n u J) b :=
  Split.tools (product F h.length h.pos h.width (h.big.trans h.width))
    (regular F h.length h.width (show n ≤ 2^J by have := h.log; omega))
    (fun _ hb => fitter h.length (by omega) h.log h.index)
    (size (by have := h.log; omega) h.index) hk (plan_limit F h d)

theorem fee_limit (d : ℕ) :
    Split.fee n r (samples J) (baseTime (low F r) n r) (5000*(n+1)^2)
      (q J d) (10*(J+4)) ≤ purse F n u J := by
  have hb := (budget F h).1
  have hn : 1 ≤ n*n := Nat.mul_pos h.length h.length
  have hh := Nat.mul_le_mul_right ((J+4)^3) hn
  have hx := Nat.mul_le_mul_right ((J+4)^3) (Nat.le_mul_of_pos_right n h.length)
  have ho := Nat.mul_le_mul_left (n+1) (Nat.add_le_add h.big h.digits.1)
  have hm := margin_limit J d
  have ht := tree_time F h (s:=n) (by omega)
  unfold Split.fee downWork samples q Ordering.levels purse
  ring_nf at hb hh hx ho ⊢; omega

end WLMI.Skin.Local
end

/-! # Risk and random bits of a branch solving rounded weights -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

open Rapid
theorem danger_le {N : ℕ} (hn : 0 < n) (hh : n ≤ N) :
    Spine.danger n N ≤ 512*N^4 := by
  have h1 : 1 ≤ N := by omega
  unfold Spine.danger Spine.cycleRisk Portal.error Three.risk Three.trioRisk Conga.danger
    Spine.bad Spine.steps Spine.risk Layer.limit
  calc
    _ ≤ (N+N)*(N*(N*(2*(N+N+N)+2*N))+
        (N+N)*(N*(2*(N+N+N)+2*N)+N*(2*(N+N+N)+2*N)+N*(2*(N+N+N)+2*N))+
        (N+N)*(2*N)+(2*(N+(N+N))+N)*(N*(N+N))) := by gcongr
    _ ≤ _ := by
      have := Nat.pow_le_pow_right h1 (show 3 ≤ 4 by decide)
      ring_nf at *; omega

theorem digit_fail (hn : 0 < n) (hj : n+n+n ≤ 2^J) :
    (digits J+1)*Spine.danger n (Rapid.length (n+n)) ≤ risk J 0 := by
  have ha := danger_le hn (show n ≤ Rapid.length (n+n) by have := length_ge (n+n); omega)
  have hb := (logs_small hj).1
  have hc : Rapid.length (n+n) ≤ 2^(2*(J+4)) := (length_le _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold depth; omega))
  have hd : J+4 ≤ 2^(J+4) := (Nat.le_succ _).trans (m_exp _)
  have he : 512 ≤ (2:ℕ)^(3*(J+4)) := by
    exact (show 512 ≤ (2:ℕ)^9 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ (120*(J+4)^2)*(512*(Rapid.length (n+n))^4) := Nat.mul_le_mul (digits_le _) ha
    _ ≤ (2^(3*(J+4))*(2^(J+4))^2)*(2^(3*(J+4))*(2^(2*(J+4)))^4) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hd _))
        (Nat.mul_le_mul he (Nat.pow_le_pow_left hc _))
    _ ≤ _ := by
      unfold Tiers.risk
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem down_fail (hj : n+n+n ≤ 2^J) : downRisk n ≤ risk J 0 := by
  have ha : n+1 ≤ 2^(J+4) := by rw [pow_add]; have := m_exp J; norm_num; omega
  calc
    _ ≤ 2^6*(2^(J+4))^3 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left ha _)
    _ ≤ _ := by
      unfold Tiers.risk; rw [← pow_mul,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

def speed (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square) :=
  10^26*(rate F+1+Spine.digitFactor W+scale F M S+factor F M S*1500^15)
def allowance (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (J u : ℕ) :=
  speed F W M S * u^30*(J+4)^32
def cheap (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (J u : ℕ) :=
  speed F W M S * u^28*(J+4)^32

theorem spend (_h : Size n r u J) : purse F n u J ≤ n*cheap F W M S J u := by
  apply le_trans (b:=1000000000000000*(rate F)*u^28*(J+4)^32*n)
  · unfold purse price aux
    apply le_trans (b:=1000000000000000*(n*(rate F*u^28)*(J+4)^32))
    · gcongr; omega
    · exact le_of_eq (by ring)
  · unfold cheap; rw [mul_comm n]; gcongr; unfold speed; omega

theorem small_tape (hn : 0 < n) (hj : n+n+n ≤ 2^J)
    (G : Three.Gear n (Rapid.length (n+n)) (depth (n+n)) (bins (n+n)))
    (I : Spine.Kit K n (depth (n+n)))
    (B : Spine.Motor K n r (depth (n+n)) (samples J)) :
    (digits J+1)*((Spine.digit G I B).cost+1) ≤
      30000000*n*n*(J+4)^4 := by
  have hl := logs_small hj
  have ht := (paid_tape (samples J) (by omega : 0 < n+n)).trans
    (show _ ≤ 40*(n+n)*(J+4)*(201*(J+4)) by unfold samples; gcongr _*?_*?_<;> omega)
  have hc : (bits (n+n) (samples J)).cost ≤ (bits (Rapid.length (n+n)) (samples J)).cost := by
    simp only [bits,Source.cost]
    have := length_ge (n+n); gcongr; omega
  have he : 1 ≤ n*(J+4)^2 := Nat.mul_pos hn (by positivity)
  have hh := Nat.le_mul_of_pos_right (n*(J+4)^2) hn
  have hb : (Spine.digit G I B).cost+1 ≤ 200000*n*n*(J+4)^2 := by
    rw [Spine.tape]
    have h₀ := Nat.mul_le_mul_left (n+1) ht
    have h₁ := Nat.mul_le_mul_left (n+1) hc
    ring_nf at he hh h₀ h₁ ⊢; omega
  exact (Nat.mul_le_mul (digits_le _) hb).trans (by ring_nf; omega)

end WLMI.Skin.Local
end

/-! # The full charge for the compact scaling procedure -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

open Rapid

variable (h : Size n r u J)
include h

theorem tape_le :
    30000000*n*n*(J+4)^4 ≤ n*cheap F W M S J u := by
  calc
    _ ≤ 30000000*n*aux F u*(J+4)^32 := by
      have := min_aux F h.unit h.width
      gcongr; omega
    _ = n*(30000000*rate F*u^28*(J+4)^32) := by unfold aux; ring
    _ ≤ _ := by unfold cheap; gcongr; unfold speed; omega

theorem scales :
    Spine.volume n r (depth (n+n)) (samples J) (bins (n+n)) ≤
      2000*n*u^30*(J+4)^6 := by
  obtain ⟨hb,hl⟩ := logs_small h.log
  have he : MM.root r ≤ 2*u^10 := by
    have hm := root_small (u:=u^2) (n:=r) (h.rank.trans_eq (by ring)) (pow_pos h.unit _)
    rw [← pow_mul] at hm; exact hm
  have ht : Nat.clog 2 r ≤ J := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (by have := h.big; have := h.log; omega)
  unfold Spine.volume Spine.logs Half.logs depth samples
  calc
    _ ≤ n*u^20*(2*u^10)*((2*(J+4))*(2*(J+4)*(201*(J+4))*(J+4)^2))*(J+4) := by
      gcongr n*?_*?_* (?_* (?_*?_*?_^2))*?_ <;> first | exact h.rank | omega
    _ ≤ _ := by ring_nf; omega

theorem basic (y : Spine.Motor K n r (depth (n+n)) (samples J)) :
    Copanel.charges y (baseTime (low F r) (n+r) r) (baseTime (low F r) n r)
      (block F n u) (bins (n+n)) ≤ 10^14*price F n u J+Spine.minutes y (bins (n+n)) := by
  obtain ⟨ha,hb⟩ := budget F h
  have hn : 1 ≤ n*n := Nat.mul_pos h.length h.length
  have hh := Nat.mul_le_mul_right ((J+4)^3) hn
  have hx := Nat.mul_le_mul_right ((J+4)^3) (Nat.le_mul_of_pos_right n h.length)
  have ht := tree_time F h (s:=n) (by omega)
  have hy := tree_time F h (s:=n+r) le_rfl
  have hi := h.big
  have hj := h.log
  have hl : Ordering.levels (n+r) ≤ J :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  have hl' : Ordering.levels n ≤ J := h.digits.1
  have hw := Nat.pow_le_pow_left (by omega : n+r+1 ≤ n+n+1) 2
  have hd := Nat.mul_le_mul (by omega : n+r+1 ≤ n+n+1)
    (by omega : r+Ordering.levels (n+r)+1 ≤ n+J+1)
  have hm := Nat.mul_le_mul_left (n+1) hl'
  unfold Copanel.charges Copanel.time Copanel.setFee Copanel.fee block
  ring_nf at ha hh hx hw hd hm ⊢; omega

theorem priced : price F n u J ≤ rate F * (n*u^30*(J+4)^6) := by
  unfold price aux
  calc
    _ ≤ n*(rate F*u^30)*(J+4)^6 := by
      have := h.unit
      gcongr <;> omega
    _ = _ := by ring

def tick (W : Spine.Supply) (h : Size n r u J) : Spine.Motor K n r (depth (n+n)) (samples J) :=
  Spine.motor W h.length h.big h.near _ _

def load (F : Sharp) (W : Spine.Supply) :=
  10^14*rate F+2000*Spine.digitFactor W

theorem tally :
    Copanel.charges (tick (K:=K) W h) (baseTime (low F r) (n+r) r)
      (baseTime (low F r) n r) (block F n u) (bins (n+n)) ≤ load F W*(n*u^30*(J+4)^6) := by
  apply le_trans (basic F h _)
  unfold load
  rw [add_mul,mul_assoc (10^14),mul_comm 2000,mul_assoc (Spine.digitFactor W)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (priced F h))
    ((Spine.digit_le (K:=K) h.length h.pos h.near W h.big (depth (n+n)) (samples J) (bins (n+n))).trans
      (Nat.mul_le_mul_left _ ((scales h).trans_eq (by ring))))

theorem work_le (d : ℕ) :
    Copanel.work (tick (K:=K) W h) (baseTime (low F r) (n+r) r)
      (baseTime (low F r) n r) (block F n u) (bins (n+n))
        (digits J) (policy J d).margin ≤ n*allowance F W M S J u := by
  have hm := margin_limit J d
  have hd := digits_le J
  have hg := Nat.mul_le_mul hd (tally (K:=K) F W h)
  have hp := (budget F h).1.trans (priced F h)
  have hn : 1 ≤ n*n := Nat.mul_pos h.length h.length
  have hx := Nat.mul_le_mul_right ((J+4)^3) hn
  have hy := Nat.mul_le_mul_right ((J+4)^3) (Nat.le_mul_of_pos_right n h.length)
  have he := Nat.mul_le_mul_left (n*u^30) (Nat.pow_le_pow_right (by omega : 0 < J+4)
    (by decide : 6 ≤ 8))
  have hz := Nat.mul_le_mul_left (rate F) he
  apply le_trans (b:=n*((120*load F W+1000000*rate F)*u^30*(J+4)^8))
  · unfold Copanel.work
    ring_nf at hg hp hx hy hz hd ⊢; omega
  · unfold allowance
    gcongr
    · unfold load speed; omega
    · omega

end WLMI.Skin.Local
end
