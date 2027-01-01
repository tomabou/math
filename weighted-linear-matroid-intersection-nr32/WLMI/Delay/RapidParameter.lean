import WLMI.Pairs.OfferCost
import WLMI.Distances.HalfFee
import WLMI.Delay.RapidClose
import WLMI.Delay.RapidOpen
import WLMI.Delay.RapidScale
import WLMI.Scaling.LayerTheorem

/-! # Uniform bounds for the normalization and independent check -/
noncomputable section
namespace WLMI.Rapid
open Gauss MM LV
variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ}
  (F : Square)

def normalization (n r : ℕ) :=
  Normalize.time (stretch (a := 2) (d := 1) F (2*(r+r))) n r

def reduction (r : ℕ) := Gauss.bound (stretch (a := 2) (d := 1) F (2*r)) r
def product (n r : ℕ) := wideFactor F*n*r*MM.root r
def inspection (n r : ℕ) := Offer.charge n r (reduction F r) (product F n r)
def small (n r : ℕ) := n*r*MM.root r*(logR r+1)

theorem shorter (hr : 0 < r) :
    stretch (a := 2) (d := 1) F (2*r) ≤ 2*sqFactor F*MM.root r := by
  apply sq_le_of_le_sq
  have hs := stretch_bound (a := 2) (d := 1) F (by decide) (show 0 < 2*r by omega)
  calc
    _ ≤ (sqFactor F)^2 * (2*r) := by rw [pow_one] at hs; exact hs
    _ ≤ (sqFactor F)^2 * (4*MM.root r ^ 2) :=
      Nat.mul_le_mul_left _ (by have := root_sq r; omega)
    _ = _ := by ring

theorem normal_le (hr : 0 < r) :
    normalization F n r ≤ 440000*sqFactor F*small n r := by
  unfold normalization Normalize.time
  calc
    _ ≤ 220000*(2*sqFactor F*MM.root r)*n*r*(logR r+1) := by
      gcongr; exact Layer.stretch_square F hr
    _ = _ := by unfold small; ring

theorem reduction_le (hr : 0 < r) (hn : r ≤ n) :
    reduction F r ≤ (17000+192*sqFactor F)*small n r := by
  have ha : 1 ≤ MM.root r := Nat.succ_pos _
  have hh : Nat.clog 2 r ≤ logR r :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((by omega : r ≤ 2*r).trans (Nat.le_pow_clog (by decide) _))
  unfold reduction Gauss.bound Gauss.level
  calc
    _ ≤ (17000+192*sqFactor F)*MM.root r*(logR r+1)*n*r := by
      have hh' := shorter F hr
      gcongr; ring_nf at hh' ⊢; omega
    _ = _ := by unfold small; ring

theorem check_le (hr : 0 < r) (hn : r ≤ n) :
    inspection F n r ≤ (40000+400*sqFactor F)*small n r := by
  have ha := reduction_le F hr hn
  have hb : product F n r ≤ (1200+2*sqFactor F)*small n r := by
    unfold product wideFactor small
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hc : n*r ≤ small n r :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd := Nat.mul_le_mul_right r hn
  have he := Nat.le_mul_of_pos_right n hr
  unfold inspection Offer.charge
  ring_nf at ha hb hc hd he ⊢; omega

end WLMI.Rapid
end

/-! # Linear cost of a single adjustment -/
noncomputable section
namespace WLMI.Rapid
open Half Near
variable {r n h l k : ℕ}

theorem scale_le (h l k : ℕ) : Sparse.scaleFactor h l ≤ logs h l k :=
  Nat.le_mul_of_pos_right _ (by positivity : 0 < (k+1)^2)

theorem overhead (hr : 0 < r) (hn : r ≤ n) :
    n*r ≤ n*r*logs h l k ∧ r*r ≤ n*r ∧ n ≤ n*r ∧
    n*l ≤ n*r*logs h l k := by
  have hp := Nat.le_mul_of_pos_right (n*r) (by unfold logs; positivity : 0 < logs h l k)
  have hh := Nat.le_mul_of_pos_right n hr
  exact ⟨hp,Nat.mul_le_mul_right _ hn,hh,
    (Nat.mul_le_mul_right l hh).trans (by gcongr; unfold logs; ring_nf; omega)⟩

theorem renew_time (hr : 0 < r) (hn : r ≤ n) :
    renewFee r n (width r) h l ≤ 110000000*(n*r*logs h l k) := by
  have hu : unitFee (width r) h l ≤ 50000000*(r*logs h l k) :=
    le_trans (by unfold unitFee; gcongr; omega) (site_time hr)
  obtain ⟨ha,hb,hc,hd⟩ := overhead (h := h) (l := l) (k := k) hr hn
  have hx := Nat.mul_le_mul hn hu
  have hy := Nat.mul_le_mul_left n hu
  unfold renewFee
  ring_nf at hx hy ha hc ⊢; omega

theorem open_time (hr : 0 < r) (hn : r ≤ n) :
    beginFee n r h l k ≤ 4200000000*(n*r*logs h l k) := by
  have ha := search_time (h := h) (l := l) (k := k) hr hn
  have hb := renew_time (h := h) (l := l) (k := k) hr hn
  obtain ⟨hc,hd,he,_⟩ := overhead (h := h) (l := l) (k := k) hr hn
  unfold beginFee setupFee resetFee
  ring_nf at ha hb hc hd he ⊢; omega

theorem close_time (hr : 0 < r) (hn : r ≤ n) :
    closeFee n r h l ≤ 210000000*(n*r*logs h l k) := by
  obtain ⟨ha,_,hc,hd⟩ := overhead (h := h) (l := l) (k := k) hr hn
  have he := Nat.mul_le_mul_left (n*r) (scale_le h l k)
  have hf := Nat.le_mul_of_pos_left l (hr.trans_le hn)
  unfold closeFee branchFee Sparse.phaseFee
  ring_nf at ha hc hd he hf ⊢; omega

theorem pivot_time (M : MM.Shapes) (h l k n r : ℕ) :
    Sparse.moveRate M h l n r ≤
      (64000000+5*Delay.rate M)*n*MM.root r*logs h l k := by
  have hs := scale_le h l k
  have he : 0 < MM.root r := Nat.succ_pos _
  unfold Sparse.moveRate Sparse.perPivot Sparse.single Sparse.editFee
  calc
    _ ≤ (60000000+5*Delay.rate M)*logs h l k*n*MM.root r+
        4000000*logs h l k*n*MM.root r := by
      apply Nat.add_le_add
      · gcongr
      · apply le_trans _ (Nat.le_mul_of_pos_right _ he); gcongr
    _ = _ := by ring

end WLMI.Rapid
end

/-! # One digit in input-linear times square-root-rank time up to logarithms -/
noncomputable section
namespace WLMI.Rapid
open MM LV
open Half (logs)
variable {r n h l k : ℕ}

theorem step_time (hr : 0 < r) (hn : r ≤ n) :
    stepFee n r h l k ≤ 4500000000*(n*r*logs h l k) := by
  have ha := open_time (h := h) (l := l) (k := k) hr hn
  have hb := close_time (h := h) (l := l) (k := k) hr hn
  obtain ⟨hc,hd,he,_⟩ := overhead (h := h) (l := l) (k := k) hr hn
  unfold stepFee testFee cycleFee
  ring_nf at ha hb hc hd he ⊢; omega

def coefficient (M : Shapes) := 70000000000+3000*Delay.rate M
def volume (n r h l k : ℕ) := n*r*MM.root r*logs h l k*(logR r+1)

theorem mul_all (_hr : 0 < r) :
    n*r*MM.root r ≤ volume n r h l k := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ (by omega : 0 < logR r+1))
  exact Nat.le_mul_of_pos_right _ (by unfold logs; positivity)

theorem work_time (M : Shapes) (hr : 0 < r) (hn : r ≤ n) :
    work M n r h l k (2*MM.root (5*r),5*r*(Nat.clog 2 r+2)) ≤
      1+(51000000000+50*Delay.rate M)*volume n r h l k := by
  have ha := Nat.mul_le_mul (Layer.root_five hr) (step_time (h := h) (l := l) (k := k) hr hn)
  have hh : Nat.clog 2 r ≤ logR r :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((by omega : r ≤ 2*r).trans (Nat.le_pow_clog (by decide) _))
  have hb := Nat.mul_le_mul
    (show 5*r*(Nat.clog 2 r+2) ≤ 5*r*(2*(logR r+1)) by gcongr; omega) (pivot_time M h l k n r)
  unfold work
  dsimp only
  apply le_trans (Nat.add_le_add (Nat.add_le_add_left ha 1) hb)
  unfold volume; ring_nf; omega

theorem restore_time (M : Shapes) (hr : 0 < r) (hn : r ≤ n) :
    Delay.big M r n ≤ 1024*Delay.rate M*volume n r h l k := by
  apply (Delay.big_le M hr hn).trans
  unfold Delay.levy
  calc
    _ ≤ (1024*r)*(Delay.rate M*n*MM.root r) := by gcongr; exact outer_hi hr
    _ = 1024*Delay.rate M*(n*r*MM.root r) := by ring
    _ ≤ _ := by gcongr; exact mul_all hr

theorem bill_time (M : Shapes) (hr : 0 < r) (hn : r ≤ n) :
    bill M n r h l k (5*r) ≤ coefficient M*volume n r h l k := by
  have ha := work_time (h := h) (l := l) (k := k) M hr hn
  have hb := restore_time (h := h) (l := l) (k := k) M hr hn
  have hc : n*r ≤ volume n r h l k :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (mul_all hr)
  have hd := Nat.le_mul_of_pos_right n hr
  unfold bill loadFee unloadFee coefficient
  ring_nf at ha hb hc hd ⊢
  omega

end WLMI.Rapid
end

/-! # Choosing the capacity and the error probability -/
noncomputable section
namespace WLMI.Rapid
open LV
variable {K : Type} [Field K] [DecidableEq K] {r n k N h g l : ℕ}

def bins (n : ℕ) := Nat.clog 2 (4*n)
def length (n : ℕ) := (bins n+1)*2^bins n
def depth (n : ℕ) := 2*bins n

theorem power (n : ℕ) : 4*n ≤ 2^bins n := Nat.le_pow_clog (by decide) _
theorem cap (hr : 0 < r) (hn : r ≤ n) : n+r+r < 2^bins n := by have := power n; omega

theorem length_ge (n : ℕ) : 4*n ≤ length n :=
  (power n).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem length_le (n : ℕ) : length n ≤ 2^depth n := by
  have ha (k : ℕ) : k+1 ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  unfold length depth
  rw [two_mul,pow_add]
  exact Nat.mul_le_mul_right _ (ha _)

def device (hr : 0 < r) (hn : r ≤ n) (l : ℕ) :
    Kit K r n (length n) (depth n) (bins n) l :=
  kit hr hn (cap hr hn) le_rfl (length_le n) l

theorem digit_risk (hr : 0 < r) (hn : r ≤ n) (hN : n ≤ N) :
    digitRisk n r N ≤ 128*N^4 := by
  have hp : 1 ≤ N := by omega
  have hc : Conga.danger (n+r) N ≤ N*(2*(N+N)+2*N) := by
    unfold Conga.danger; gcongr; omega
  unfold digitRisk cycleRisk beginRisk Half.searchRisk Sparse.badCount Sparse.risk Layer.limit
  calc
    _ ≤ (N+N)*(N*(N*(2*(N+N)+2*N))+(N+N+N)*(N*(2*(N+N)+2*N))+N*(2*N)+
        (2*(N+N)+N)*(N*(2*N)+N*(2*N))) := by gcongr <;> omega
    _ ≤ _ := by
      have ha := Nat.pow_le_pow_right hp (show 3 ≤ 4 by decide)
      ring_nf at ha ⊢; omega

theorem paid_tape (l : ℕ) (hn : 0 < n) :
    (bits (length n) l).cost ≤ 40*n*(bins n+1)*(l+1) := by
  have he : 2^bins n ≤ 2*(4*n) := MM.padded_side (by decide) (by omega)
  have ha : length n ≤ (bins n+1)*(2*(4*n)) := Nat.mul_le_mul_left _ he
  have hb := Nat.mul_le_mul_left l ha
  have hc := Nat.le_mul_of_pos_right l hn
  simp only [bits,Source.cost]
  ring_nf at hb hc ⊢; omega

theorem bins_le {a : ℕ} (hn : n ≤ 2^a) : bins n ≤ a+2 :=
  (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by rw [pow_add]; norm_num; omega)

end WLMI.Rapid
end

/-! # Choosing parameters independent of field elements and weights -/
noncomputable section
namespace WLMI.Rapid
open MM LV
variable {n r h l k g : ℕ}

theorem volume_small : small n r ≤ volume n r h l k := by
  unfold small volume
  apply Nat.mul_le_mul_right
  exact Nat.le_mul_of_pos_right _ (by unfold Half.logs; positivity)

end WLMI.Rapid
end
