import WLMI.Uniformity.TwinFar
import WLMI.Recursion.LocalTheorem
import WLMI.Uniformity.TwinPress

/-! # Precision for at most one hundred reductions of the ground set -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

structure Scale (n J L : ℕ) : Prop where
  pos : 0 < n
  fits : n+n+n ≤ 2^J
  high : 128*(128*J+4) ≤ L

def plan (J L i : ℕ) : Policy :=
  ⟨4*(L+4)-i*(128*J+4),10*(L+4),60*(L+4)-i*(2*(128*J+4)),110*(L+4)⟩
def shift (J L i : ℕ) := (plan J L i).margin + (128*J+4)

def relax {g : Flag.Range} (p : Split.CallBound n r (samples L) (policy L d) g a b c)
    (hd : d ≤ 4) (J i : ℕ) :
    Split.CallBound n r (samples L) (plan J L i) g a b c := by
  let packet := p
  let P := packet.program
  have eP : coherent% P := packet.joint
  have hh := packet.cert
  refine ⟨P,eP,fun o => ?_⟩
  obtain ⟨hp,ht⟩ := hh o
  refine ⟨⟨?_⟩,ht⟩
  intro z A w x y ρ hs hr hx hw
  have h₁ : (plan J L i).debt ≤ (policy L d).debt :=
    le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (by omega : 4 ≤ 8-d))
  have h₂ : (plan J L i).margin ≤ (policy L d).margin :=
    le_trans (Nat.sub_le _ _) (Nat.mul_le_mul_right _ (by omega : 60 ≤ 100-d*10))
  have h₃ := hx.relax (mul_le_mul_of_nonneg_right (amp_mono h₁) hr)
  apply (hp.run z A w x y ρ hs hr h₃ hw).weaken _ le_rfl le_rfl
  intro d h; exact h.weaken le_rfl le_rfl (mul_le_mul_of_nonneg_right (amp_mono h₂) hr)

namespace Scale
variable (e : Scale n J L)
include e
theorem low : 0 < J := by
  have he := e.fits; have := e.pos
  by_contra! hh
  rw [show J=0 by omega,pow_zero] at he; omega
theorem le : 128*J ≤ L := by have := e.high; omega
theorem log : n+n+n ≤ 2^(128*J) :=
  e.fits.trans (Nat.pow_le_pow_right (by decide) (by omega))
theorem top : n+n+n ≤ 2^L := e.log.trans (Nat.pow_le_pow_right (by decide) e.le)
theorem head : n ≤ 2^L := by have := e.top; omega
theorem letters : n+n < 2^samples L := sample_large e.top
theorem resize (hs : 0 < s) (hn : s ≤ n) : Scale s J L := ⟨hs,by have := e.fits; omega,e.high⟩

theorem planning (i : ℕ) :
    sizeOK (plan J L i) n (128*J) (stride L) (digits L) := by
  have hh := e.high
  obtain ⟨ha,_,hc⟩ := Tiers.size (d:=4) e.head (by omega)
  refine ⟨⟨ha.margin,ha.factor,by have := e.low; omega⟩,by have := e.log; omega,?_⟩
  apply le_trans _ hc
  exact mul_le_mul_of_nonneg_left (amp_mono (Nat.mul_le_mul_left _ (Nat.add_le_add_right e.le 1)))
    (mul_nonneg (by positivity) (amp_pos _).le)

theorem enough (hi : i ≤ 100) : DigitsOK (plan J L i) n := by
  have h := Tiers.enough e.head (by decide : 4 ≤ 6)
  have hl : (plan J L i).debt ≤ (policy L 4).debt := Nat.sub_le _ _
  have hu : (plan J L i).margin ≤ (policy L 4).margin := Nat.sub_le _ _
  have hh : (policy L 4).error ≤ (plan J L i).margin := by
    have := e.high; have := Nat.mul_le_mul_right (2*(128*J+4)) hi
    change 10*(L+4) ≤ 60*(L+4)-i*(2*(128*J+4)); omega
  have hg := (add_le_add_left (amp_mono hl) _).trans h.error
  exact ⟨hg,hg.trans (amp_mono hh),(mul_le_mul_of_nonneg_left (amp_mono hu) (by positivity)).trans h.span⟩

theorem bridge (hi : i < 100) :
    FitsPolicy (plan J L (i+1)) (plan J L i) n (shift J L (i+1)) := by
  have ha := Tiers.multiple (show n ≤ 2^(128*J) by have := e.log; omega)
  have hh := e.high
  have hu := Nat.mul_le_mul_right (128*J+4) hi.le
  have hv := Nat.mul_le_mul_right (2*(128*J+4)) hi.le
  have hn : (0:ℝ) ≤ n := by positivity
  constructor
  · apply le_trans (b:=amp ((plan J L (i+1)).debt+(128*J+4)))
    · rw [amp_add]
      have h1 := mul_le_mul_of_nonneg_left ha (amp_pos (plan J L (i+1)).debt).le
      have h2 := mul_le_mul_of_nonneg_left (amp_one (plan J L (i+1)).debt) hn
      linarith only [h1,h2,amp_pos (plan J L (i+1)).debt]
    · apply amp_mono
      change 4*(L+4)-(i+1)*(128*J+4)+(128*J+4) ≤ 4*(L+4)-i*(128*J+4)
      rw [Nat.succ_mul i]; omega
  · exact le_rfl
  · apply le_trans (b:=amp (shift J L (i+1)+(128*J+4)))
    · rw [amp_add]; exact mul_le_mul_of_nonneg_left (by linarith) (amp_pos _).le
    · apply amp_mono
      unfold shift plan; dsimp only; rw [Nat.succ_mul i]; omega
  · unfold shift; rw [amp_add]
    have h1 : amp (plan J L i).error ≤ amp (plan J L (i+1)).margin := by
      apply amp_mono
      unfold plan; dsimp only; rw [Nat.succ_mul i]; omega
    have h2 := amp_one (plan J L i).error
    have h3 := mul_le_mul_of_nonneg_left ha (amp_pos (plan J L (i+1)).margin).le
    linarith only [hn,h1,h2,h3,mul_le_mul_of_nonneg_left h1 hn,mul_le_mul_of_nonneg_left h2 hn]

end Scale
end WLMI.Skin.Long
end

/-! # Sizes of the projection and of the sample used for selecting it -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

structure Region (n r u J L : ℕ) : Prop extends Scale n J L where
  hr : 0 < r
  big : r ≤ n
  rank : r ≤ u^20
  shape : u^20 ≤ 2^30*r
  room : 30000*(128*J) ≤ u
  thick : 2^1000 ≤ r

def cut (n r u : ℕ) := min n (r+n/u^2+1)
def draws (n r u J L : ℕ) := min n (u^2*Survey.demand (r+r) J (samples L))
def child (n r u J : ℕ) := min n (cut n r u*Ball.quota (128*J))

namespace Region
variable (e : Region n r u J L)
include e
theorem inside (hr : r ≤ s) (hn : s ≤ n) : Region s r u J L :=
  ⟨e.resize (e.hr.trans_le hr) hn,e.hr,hr,e.rank,e.shape,e.room,e.thick⟩
theorem unit : 1 ≤ u := by have := e.room; have := e.low; omega
theorem localBase : Local.Size r r u L := by
  refine ⟨e.hr,le_rfl,e.rank,Nat.pow_le_pow_right e.hr (by decide),?_⟩
  have := e.big; have := e.top; omega
theorem cut_le : cut n r u ≤ n := min_le_left ..
theorem cut_pos : r ≤ cut n r u := le_min e.big ((Nat.le_add_right r _).trans (Nat.le_add_right _ _))
theorem room_cut : n ≤ cut n r u*u^2 := by
  have hu := pow_pos (show 0 < u from e.unit) 2
  unfold cut
  rcases le_total n (r+n/u^2+1) with h|h
  · rw [min_eq_left h]; exact Nat.le_mul_of_pos_right _ hu
  · rw [min_eq_right h]
    exact (Nat.lt_mul_div_succ n hu).le.trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega))

theorem far (ho : ¬ Local.close n r) : u^2*r ≤ 8*n := by
  change ¬ n^10 ≤ r^11 at ho
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
  rw [mul_pow,← pow_mul,mul_pow]
  calc
    _ ≤ 2^30*r*r^10 := Nat.mul_le_mul_right _ e.shape
    _ = 2^30*r^11 := by ring
    _ ≤ _ := Nat.mul_le_mul (by decide) (by omega)

theorem payload (ho : ¬ Local.close n r) : cut n r u*u^2 ≤ 17*n := by
  apply (Nat.mul_le_mul_right _ (min_le_right n (r+n/u^2+1))).trans
  rw [add_mul,add_mul,one_mul]
  have h₁ := Nat.div_mul_le_self n (u^2)
  have h₂ := e.far ho
  have h₃ : u^2 ≤ 8*n := le_trans (Nat.le_mul_of_pos_right _ e.hr) h₂
  rw [mul_comm (u^2)] at h₂
  omega

theorem child_le : child n r u J ≤ n := min_le_left ..
theorem child_pos : r ≤ child n r u J :=
  le_min e.big (e.cut_pos.trans (Nat.le_mul_of_pos_right _ (by
    unfold Ball.quota; have := e.low; omega)))

theorem smaller (ho : ¬ Local.close n r) : child n r u J*u ≤ n := by
  have h : 17*Ball.quota (128*J) ≤ u := by have := e.room; unfold Ball.quota; omega
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 17)
  calc
    _ ≤ 17*(cut n r u*Ball.quota (128*J)*u) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (min_le_right ..))
    _ = cut n r u*u*(17*Ball.quota (128*J)) := by ring
    _ ≤ cut n r u*u*u := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [mul_assoc,← sq]; exact e.payload ho

theorem room_draw :
    Survey.Room n (draws n r u J L) (r+r) (cut n r u) J (samples L) := by
  have ht : 0 < Survey.demand (r+r) J (samples L) := by unfold Survey.demand; omega
  have hu := e.unit
  refine ⟨lt_min e.pos (Nat.mul_pos (by positivity) ht),min_le_left ..,e.fits,e.low,?_⟩
  intro hm
  unfold draws at *
  rw [min_eq_right (by omega)]
  apply (Nat.mul_le_mul_right _ e.room_cut).trans
  exact le_of_eq (by ring)

end Region
end WLMI.Skin.Long
end

/-! # Dimensions for batching the changes of basis in a large ground set -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid

def buffer (r : ℕ) := 2 ^ Nat.clog 2 (MM.root r)

theorem capacity (r : ℕ) : r ≤ buffer r ^ 2 :=
  (MM.root_sq _).trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

theorem ceiling (hr : 0 < r) : buffer r ^ 2 ≤ 16*r := by
  have ht : buffer r ≤ 2*MM.root r := MM.padded_side (by decide) (Nat.succ_pos _)
  apply (Nat.pow_le_pow_left ht 2).trans
  rw [mul_pow]
  have := MM.root_bound hr; omega

namespace Region
variable (e : Region n r u J L)
include e

set_option exponentiation.threshold 6500 in
theorem wide (ho : ¬ Local.close n r) : (2*buffer r)^200 ≤ n^93 := by
  have hw : (2*buffer r)^2 ≤ 2^6*r := by rw [mul_pow]; have := ceiling e.hr; omega
  apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
  calc
    _ = ((2*buffer r)^2)^1000 := by rw [← pow_mul,← pow_mul]
    _ ≤ (2^6*r)^1000 := Nat.pow_le_pow_left hw _
    _ = (2^1000)^6 * r^1000 := by rw [mul_pow,← pow_mul,← pow_mul]
    _ ≤ r^6*r^1000 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e.thick _)
    _ ≤ (r^11)^93 := by
      rw [← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right e.hr (by decide)
    _ ≤ (n^10)^93 := Nat.pow_le_pow_left (le_of_not_ge ho) _
    _ = _ := by rw [← pow_mul,← pow_mul]

theorem sizes (ho : ¬ Local.close n r) :
    Menu.Sizes n (Menu.space (buffer r) (depth (n+n))) (buffer r) (depth (n+n)) := by
  refine ⟨⟨_,rfl⟩,?_,by have := power (n+n); unfold depth; exact le_trans (show n+n ≤ 2^bins (n+n) by omega) (Nat.pow_le_pow_right (by decide) (by omega)),rfl⟩
  apply le_of_pow_le_pow_left₀ (by decide : (93:ℕ) ≠ 0) (Nat.zero_le _)
  apply le_trans _ (e.wide ho)
  rw [← pow_mul]
  have hp : 0 < buffer r := by unfold buffer; positivity
  exact (Nat.pow_le_pow_right hp (by decide : 2*93 ≤ 200)).trans (Nat.pow_le_pow_left (by omega) _)

def supply (e : Region n r u J L) (W : Menu.Stock (samples L) L (L^t)) (ho : ¬ Local.close n r) :
    Menu.Supply n (Menu.space (buffer r) (depth (n+n))) (buffer r)
      (depth (n+n)) (samples L) (L^t) := by
  have hs := e.sizes ho
  have hj := e.high
  have := e.low
  have hh := (logs_small e.fits).1
  have hx := e.fits
  apply hs.supply W (e.wide ho)
  · exact le_trans (show 8*n ≤ 2^(J+3) by rw [pow_add]; omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
  · have h₁ : Menu.stretch (depth (n+n)) ≤ 2^(L-J) := by
      apply le_trans _ (Nat.lt_two_pow_self).le
      unfold Menu.stretch depth; omega
    apply le_trans (Nat.le_succ _)
    apply hs.len.trans
    apply (Nat.mul_le_mul h₁ (hs.short.trans (show n ≤ 2^J by omega))).trans
    rw [← pow_add,Nat.sub_add_cancel (by omega)]

end Region
end WLMI.Skin.Long
end

/-! # Union bounds subject to the depth limit -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Long
open Function Model LV WLMI.Flag WLMI.Flag.Tiers
variable {K : Type} [Field K] [DecidableEq K] {n r u J L i s d m j k h l N a b c g t B : ℕ}

open Rapid

def risk (J L i : ℕ) := 2^(44*(L+4)+i*(6*(128*J+4)))

theorem base (J L i : ℕ) : Tiers.risk L 4 ≤ risk J L i :=
  Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
theorem low (J L i : ℕ) : Tiers.risk L 0 ≤ risk J L i :=
  (risk_mono L 4).trans (base ..)

theorem end_risk (hh : 128*(128*J+4) ≤ L) (hi : i ≤ 100) :
    risk J L i ≤ Tiers.risk L 6 := by
  unfold risk Tiers.risk
  apply Nat.pow_le_pow_right (by decide)
  have := Nat.mul_le_mul_right (6*(128*J+4)) hi; omega

theorem portal {x : ℕ} (hx : 1 ≤ x) (hn : n ≤ x) (hN : N ≤ x^2) :
    Portal.error n N ≤ 64*x^6 := by
  have hn' := hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have hg : Conga.danger (n+n+n) N ≤ 8*x^4 := by
    unfold Conga.danger
    apply le_trans (b:=x^2*(2*(x^2+x^2+x^2)+2*x^2))
    · gcongr
    · exact le_of_eq (by ring)
  unfold Portal.error Three.risk Three.trioRisk
  apply le_trans (b:=x^2*(8*x^4)+(x^2+x^2)*(8*x^4+8*x^4+8*x^4)+(x+x)*(2*x))
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) x; gcongr; omega
  · have := Nat.pow_le_pow_right hx (show 2 ≤ 6 by decide)
    ring_nf at this ⊢; omega

namespace Scale
variable (e : Scale n J L)
include e

theorem small :
    L+4 ≤ 2^(L+4) ∧ n ≤ 2^(L+4) ∧ Rapid.length (n+n) ≤ (2^(L+4))^2 ∧
    depth (n+n)+4 ≤ 2*2^(L+4) := by
  have hl := (logs_small e.top).1
  have hh := m_exp (L+4)
  exact ⟨by omega,e.head.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (length_le (n+n)).trans (by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by unfold depth; omega)),by unfold depth; omega⟩

theorem survey :
    Survey.risk n (Rapid.length (n+n)) J ≤ Tiers.risk L 0 := by
  let x := 2^(L+4)
  obtain ⟨ha,hb,hc,_⟩ := e.small
  have hq := e.high
  have hp : 1 ≤ x := Nat.succ_le_of_lt (by unfold x; positivity)
  have hr := portal hp hb hc
  have ht : x ≤ x^6 := Nat.le_self_pow (by decide) _
  have hx : 200 ≤ x^2 := by
    unfold x; rw [← pow_mul]
    exact (show 200 ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 200*x^6 := by unfold Survey.risk; unfold Portal.error at hr; unfold x at *; omega
    _ ≤ x^2*x^6 := Nat.mul_le_mul_right _ hx
    _ ≤ x^20 := by rw [← pow_add]; exact Nat.pow_le_pow_right hp (by decide)
    _ = _ := by unfold x Tiers.risk; rw [← pow_mul,mul_comm _ 20]

theorem digit (hk : k ≤ n) :
    (digits L+1)*Rounds.error n k (Rapid.length (n+n)) (depth (n+n)) ≤ Tiers.risk L 0 := by
  let x := 2^(L+4)
  obtain ⟨ha,hb,hc,hd⟩ := e.small
  have hp : 1 ≤ x := Nat.succ_le_of_lt (by unfold x; positivity)
  have hr := portal hp hb hc
  have hv : 11000000 ≤ x^6 := by
    unfold x; rw [← pow_mul]
    exact (show 11000000 ≤ 2^24 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ ≤ 120*x^2 * (21*x * (64*x^6 + 1000*(2*x)^2*x^4)) := by
      apply Nat.mul_le_mul ((digits_le L).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)))
      unfold Rounds.error Rounds.moves Rounds.danger Menu.danger
      exact Nat.mul_le_mul (by unfold x at *; omega) (Nat.add_le_add hr
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)) (Nat.pow_le_pow_left hb _)))
    _ ≤ 11000000*x^9 := by ring_nf; omega
    _ ≤ x^6*x^9 := Nat.mul_le_mul_right _ hv
    _ ≤ x^20 := by rw [← pow_add]; exact Nat.pow_le_pow_right hp (by decide)
    _ = _ := by unfold x Tiers.risk; rw [← pow_mul,mul_comm _ 20]

theorem level (hk : k ≤ n) (i : ℕ) :
    rounds n (128*J) k*(16*risk J L i) ≤ risk J L (i+1) := by
  refine (Nat.mul_le_mul (rounds_risk e.pos hk e.log)
    (Nat.mul_le_mul_right _ (by decide : 16 ≤ (2:ℕ)^4))).trans ?_
  unfold risk; rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide); ring_nf; omega

end Scale
end WLMI.Skin.Long
end
