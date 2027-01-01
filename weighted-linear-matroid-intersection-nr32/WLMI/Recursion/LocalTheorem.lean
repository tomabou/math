import WLMI.Uniformity.TwinPress

/-! # The same precision contract above and below the rank threshold -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

open Rapid

theorem paid : 20000*rate F*u^28 ≤ allowance F W M S J u ∨ u = 0 := by
  by_cases hh : u = 0
  · exact .inr hh
  left
  unfold allowance
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < (J+4)^32))
  exact Nat.mul_le_mul (by unfold speed; omega) (Nat.pow_le_pow_right (by omega) (by decide))

theorem fund (hu : 0 < u) : 1 ≤ allowance F W M S J u := by
  unfold allowance speed
  exact Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) (by positivity)

variable (h : Size n r u J)
include h

theorem remap (hs : 0 < s) (he : s ≤ n) :
    4000*(s+1)^2+block F s u+3 ≤ s*allowance F W M S J u := by
  have ha := min_aux F h.unit (he.trans h.width)
  have hb := Nat.mul_le_mul_left s ha
  have hc := Nat.le_mul_of_pos_right s (hs.trans_le ha)
  have hl := Nat.mul_le_mul_left s ((paid F W M S (J:=J) (u:=u)).resolve_right h.unit.ne')
  change s*(20000*rate F*u^28) ≤ _ at hl
  unfold block
  have hh : s*20000*aux F u ≤ s*allowance F W M S J u := by
    unfold aux; exact le_trans (le_of_eq (by ring)) hl
  ring_nf at hb hc hh ⊢; omega

def digit_large (hd : d ≤ 6) :
    Split.CallBound n r (samples J) (policy J d) (some (digits J))
      (n*allowance F W M S J u) (Tiers.risk J 0) (n*cheap F W M S J u) := by
  have ho := enough (show n ≤ 2^J by have := h.log; omega) hd
  let G := Three.gear h.length
  have hi : n+n ≤ 2^depth (n+n) := by have := G.height; omega
  refine ⟨fun _ => Copanel.call (nearSelect F h.pos h.length) (nearKit F h.pos _)
    (product F h.length h.pos h.width (h.big.trans h.width)) G (Spine.kit h.length hi)
    (tick W h) (digits J) (policy J d).margin,?_,fun o => ?_⟩
  · together []
  let B := product (K:=o.El) F h.length h.pos h.width (h.big.trans h.width)
  let I := Spine.kit (K:=o.El) h.length hi
  have hg := Split.full (nearSelect F h.pos h.length) (nearKit F h.pos _) B G I
    (tick W h) ho (digits J)
  refine ⟨⟨?_⟩,(Copanel.call_tape ..).trans
    ((small_tape h.length h.log G I (tick W h)).trans (tape_le F W M S h))⟩
  intro z A w a c τ hz ht ha hw
  exact (hg.run z A w a c τ hz ht ha hw).loosen
    (work_le F W M S h d) (digit_fail h.length h.log)

def digit_short (hs : 0 < s) (he : s ≤ r) (hd : d ≤ 6) :
    Split.CallBound s r (samples J) (policy J d) (some (digits J))
      (s*(2*allowance F W M S J u)) (Tiers.risk J 0) (allowance F W M S J u) := by
  have hn := he.trans h.big
  have hp : Pool F M S s J (u^2) (u^30) (allowance F W M S J u) := by
    refine ⟨hs,(he.trans h.rank).trans_eq (by ring),by have := h.log; omega,
      le_of_eq (by ring),?_⟩
    rw [mul_right_comm]
    unfold allowance
    gcongr
    · unfold speed; omega
    · omega
  have hg := Split.borrow (fun o => product (K:=o.El) F hs h.pos (hn.trans h.width) (h.big.trans h.width)) (by together [])
    (hp.digitCall hd)
  exact hg.weaken (by have := remap F W M S h hs hn; ring_nf at this ⊢; omega) le_rfl le_rfl

def credit (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (n J u : ℕ) :=
  n*cheap F W M S J u+allowance F W M S J u

def digit_any (hs : 0 < s) (he : s ≤ n) (hd : d ≤ 6) :
    Split.CallBound s r (samples J) (policy J d) (some (digits J))
      (s*(2*allowance F W M S J u)) (Tiers.risk J 0) (credit F W M S n J u) := by
  refine if h₀ : s ≤ r then ?_ else ?_
  · exact (digit_short F W M S h hs h₀ hd).weaken le_rfl le_rfl (Nat.le_add_left ..)
  exact (digit_large F W M S (h.shrink (le_of_not_ge h₀) he) hd).weaken (Nat.mul_le_mul_left _ (by omega))
    le_rfl ((Nat.mul_le_mul_right _ he).trans (Nat.le_add_right ..))

end WLMI.Skin.Local
end

/-! # Paying for the only unbounded-precision child of a round -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

def cut (n u : ℕ) := min n (n/u^2+1)

variable (h : Size n r u J)
include h

theorem reserve : credit F W M S n J u ≤ (cut n u+1)*allowance F W M S J u := by
  have hp := pow_pos h.unit 2
  have hl : n ≤ cut n u*u^2 := by
    unfold cut
    rcases le_total n (n/u^2+1) with h'|h'
    · rw [min_eq_left h']; exact Nat.le_mul_of_pos_right _ hp
    · rw [min_eq_right h',mul_comm]; exact (Nat.lt_mul_div_succ n hp).le
  unfold credit
  rw [Nat.succ_mul]
  exact Nat.add_le_add ((Nat.mul_le_mul_right _ hl).trans_eq (by unfold cheap allowance; ring)) le_rfl

theorem charge : purse F n u J ≤ (cut n u+1)*allowance F W M S J u :=
  (spend F W M S h).trans ((Nat.le_add_right ..).trans (reserve F W M S h))

theorem overhead :
    Split.tape n (samples J) ≤ purse F n u J ∧ dispatchTime n J ≤ purse F n u J := by
  have hh := (budget F h).1
  have hp : 1 ≤ n*n := Nat.mul_pos h.length h.length
  have ha := Nat.mul_le_mul_right ((J+4)^3) hp
  have hb := Nat.mul_le_mul_right ((J+4)^3) (Nat.le_mul_of_pos_right n h.length)
  unfold Split.tape samples dispatchTime purse
  ring_nf at hh ha hb ⊢; omega

def floor (J u : ℕ) := 3000*(J+4)*u^2

theorem limit : 0 < startSize n (cut n u) J ∧ startSize n (cut n u) J ≤ (floor J u)^10 := by
  have hp := h.length
  have ht : 0 < Ball.quota J := Nat.mul_pos (by decide) h.index
  have hc : 0 < cut n u := lt_min hp (Nat.succ_pos _)
  refine ⟨lt_min hp (Nat.mul_pos hc ht),(min_le_right ..).trans ?_⟩
  have h₁ : n/u^2 ≤ u^20 :=
    Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self ..).trans (h.width.trans_eq (by ring)))
      (pow_pos h.unit _)
  have h₂ : cut n u ≤ 2*u^20 := (min_le_right ..).trans (by
    have := one_le_pow₀ (show 1 ≤ u from h.unit) (n:=20)
    omega)
  have h₃ := Nat.pow_le_pow_right (show 0 < 3000*(J+4) by omega) (by decide : 1 ≤ 10)
  rw [pow_one] at h₃
  unfold floor; rw [mul_pow,← pow_mul]
  apply le_trans _ (Nat.mul_le_mul_right _ h₃)
  exact (Nat.mul_le_mul h₂ (by unfold Ball.quota; omega : Ball.quota J ≤ 1500*(J+4))).trans_eq
    (by ring)

omit h in
theorem dense_time :
    denseTime (factor F M S) s J (floor J u) ≤ s*allowance F W M S J u := by
  have hc : factor F M S*3000^15 ≤ speed F W M S := by unfold speed; norm_num; omega
  apply le_trans (b:=s*((factor F M S*3000^15)*u^30*(J+4)^32))
  · unfold denseTime floor
    rw [mul_pow,mul_pow,← pow_mul]
    generalize J+4=x
    exact le_of_eq (by ring)
  · unfold allowance; gcongr

def child :
    let s := startSize n (cut n u) J
    Split.CallBound s r (samples J) (policy J 3) none (s*(2*allowance F W M S J u))
      (Tiers.risk J 3) (s*allowance F W M S J u) := by
  let s := startSize n (cut n u) J
  have hs : s ≤ n := min_le_left ..
  have hp := (limit h).1
  have ht := (limit h).2
  have hh := paired F M S hp ht (by have := h.log; omega : s+s+s ≤ 2^J)
  have hd := dense_time (s:=s) (J:=J) (u:=u) F W M S
  have hc := Split.borrow (fun o => product (K:=o.El) F hp h.pos (hs.trans h.width) (h.big.trans h.width)) (by together []) hh
  apply hc.weaken _ le_rfl hd
  have ha := remap F W M S h hp hs
  change 4000*(s+1)^2+block F s u+_+3 ≤ s*(2*_)
  rw [mul_left_comm s 2]
  unfold s at hd ⊢; omega

end WLMI.Skin.Local
end

/-! # The class potential pays for the selected projection and the unused tapes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

def outlay (J k t A : ℕ) := t+k*Ball.quota J*(2*A)
def openingTape (J k t A : ℕ) := k*Ball.quota J*A+t
def optionTape (J k A : ℕ) := (J+1)*(2*((k+1)*A)+1)

variable {A : ℕ}

theorem round_bound (hn : 0 < n) (hk : k ≤ n) (hp : 0 < A)
    (ht : t ≤ (k+1)*A) :
    Split.levelTime n J k t (outlay J k t A) (n*(2*A)) (2*t) (2*A)
      ≤ n*step J A := by
  have ht' :
      perRank (3*t) (3*t+outlay J k t A) (6*t) (2*t) (2*A)+30 ≤
        (k+1)*(4000*(J+4)*A) := by
    unfold perRank outlay Ball.quota
    ring_nf at ht ⊢; omega
  have hh := Nat.mul_le_mul_left (rounds n J k) ht'
  rw [← mul_assoc (rounds n J k) (k+1)] at hh
  have he := hh.trans (Nat.mul_le_mul_right _ (rounds_le hn hk))
  have hh' := Nat.le_mul_of_pos_right n hp
  unfold Split.levelTime callTime perUnit Tiers.step Ball.quota
  ring_nf at he hh' ⊢; omega

theorem tape_bound (hn : 0 < n) (hk : k ≤ n) (hp : 0 < A)
    (ht : t ≤ (k+1)*A) :
    Split.levelTape n J k t (openingTape J k t A) ((k+1)*A) (optionTape J k A)
      ≤ n*step J A := by
  have ht' : 9*t+openingTape J k t A+(k+1)*A+optionTape J k A ≤ (k+1)*(4000*(J+4)*A) := by
    have := Nat.le_mul_of_pos_right J hp
    unfold openingTape optionTape Ball.quota
    ring_nf at this ht ⊢; omega
  have hh := Nat.mul_le_mul_left (rounds n J k) ht'
  rw [← mul_assoc (rounds n J k) (k+1)] at hh
  have he := hh.trans (Nat.mul_le_mul_right _ (rounds_le hn hk))
  have hh' := Nat.le_mul_of_pos_right n hp
  unfold Split.levelTape Tiers.step
  ring_nf at he hh' ⊢; omega

variable (h : Size n r u J)
include h

def lift {w : Flag.Range} {a b c : ℕ} (hs : s ≤ n)
    (p : Split.CallBound s r (samples J) (policy J d) w a b c) (hd : d < 4)
    (hb : b ≤ Tiers.risk J 3) :
    Split.CutBound n r (samples J) (policy J 4) w s (purse F n u J+a)
      (2*Tiers.risk J 3) (c+purse F n u J) := by
  have hp := h.log
  let hx : ∀ o : Twin.World, Split.Lookups o.El n (5000*(n+1)^2) := by
    intro o s m he
    subst n
    exact extendedCode
  have hx' : ∀ {i j : ℕ} (he : i+j=n), coherent% (fun o : Twin.World => hx o he) := by
    intro i j he
    subst n
    intro A B R
    exact Twin.Proofs.WLMI.Flag.extendedCode R
  have hc := p.lift (fun o => nearKit (K:=o.El) F h.pos n) (by together [])
    hx hx' h.length (sample_large hp)
    (fits (by omega) (by decide : 4 ≤ 6) hd) hs
  have hg := (down_fail hp).trans (risk_mono J 3)
  exact hc.weaken le_rfl (Nat.add_le_add (fee_limit F h 4) le_rfl)
    (by omega) (Nat.add_le_add le_rfl (overhead F h).1)

def adaptive :
    let A := allowance F W M S J u
    let k := cut n u
    Split.Adaptive n r (samples J) (policy J 4) (digits J)
      (2*purse F n u J) (2*A) (2*Tiers.risk J 3) (optionTape J k A) := by
  let A := allowance F W M S J u
  let k := cut n u
  let t := purse F n u J
  have hx : ∀ s, 0 < s → s ≤ n →
      Split.CutBound n r (samples J) (policy J 4) (some (digits J)) s (t+s*(2*A))
        (2*Tiers.risk J 3) (2*((k+1)*A)) := by
    intro s hs hn
    have hg := lift F h hn (digit_any F W M S h hs hn (by decide : 0 ≤ 6))
      (by decide) (risk_mono J _)
    exact hg.weaken le_rfl le_rfl le_rfl
      (by rw [two_mul]; exact Nat.add_le_add (reserve F W M S h) (charge F W M S h))
  let packet := Split.adaptive h.length (show n ≤ 2^J by have := h.log; omega) hx
  let p := packet.program
  have ep : coherent% p := packet.joint
  have hh := packet.cert
  refine ⟨p,ep,fun o => ?_⟩
  obtain ⟨hp,hc⟩ := hh o
  refine ⟨⟨?_⟩,hc⟩
  intro z A w i y ρ hz hr hi hw ho
  exact (hp.run z A w i y ρ hz hr hi hw ho).loosen
    (Nat.add_le_add (by rw [two_mul]; exact Nat.add_le_add le_rfl (overhead F h).2)
      le_rfl) le_rfl

end WLMI.Skin.Local
end

/-! # Exact real-weight recursion on the compact representation when n¹⁰ ≤ r¹¹ -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Local
open Function Model Model.Build LV WLMI.Flag WLMI.Flag.Tiers Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r s u k J t a b d g : ℕ}
  (F : Sharp) (W : Spine.Supply) (M : MM.Shapes) (S : MM.Square)

variable (h : Size n r u J)

include h in
def open_child :
    let A := allowance F W M S J u
    let k := cut n u
    let t := purse F n u J
    Split.CutBound n r (samples J) (policy J 4) none (startSize n k J)
      (outlay J k t A) (2*Tiers.risk J 3) (openingTape J k t A) := by
  have he := lift F h (min_le_left ..) (child F W M S h) (by decide) le_rfl
  exact he.weaken le_rfl
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (min_le_right ..))) le_rfl
    (Nat.add_le_add (Nat.mul_le_mul_right _ (min_le_right ..)) le_rfl)

include h in
def run :
    let C := n*Tiers.step J (allowance F W M S J u)
    Split.CallBound n r (samples J) (policy J 4) none C (Tiers.risk J 4) C := by
  have hp := h.log
  have hk : cut n u ≤ n := min_le_left ..
  have hf := fund (J:=J) F W M S h.unit
  have ht := charge F W M S h
  have hd := (digit_any F W M S h h.length le_rfl (by decide : 4 ≤ 6)).weaken
    le_rfl (risk_mono J 3) (reserve F W M S h)
  have he := Split.combine (fun o => equipment (K:=o.El) F h hk _ 0 4) (by together []) (by omega)
    (open_child F W M S h) hd (adaptive F W M S h)
  apply he.weaken (round_bound h.length hk hf ht) _ (tape_bound h.length hk hf ht)
  exact (Nat.mul_le_mul_left _ (by omega)).trans (risk_step h.length hk hp (d:=3))

theorem large (hr : 0 < r) : Spine.side r ^ 30 ≤ 2^45*r*MM.root r := by
  have ha := Spine.side_hi hr
  have hb : Spine.side r ^ 10 ≤ 2^15*MM.root r := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _)
    rw [← pow_mul,mul_pow,← pow_mul]
    exact ha.trans (Nat.mul_le_mul_left _ (MM.root_sq r))
  exact (Nat.mul_le_mul ha hb).trans_eq (by ring) |>.trans' (le_of_eq (pow_add _ 20 10))

end WLMI.Skin.Local
end
