import WLMI.ColorHeight.EnvelopeBill

/-! # Specialization of the common envelope to every size in one solver -/
noncomputable section
namespace WLMI.ThreadBits.Digits
open WLMI.Height WLMI.Flag WLMI.Flag.Tiers WLMI.Skin
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {i j k q w r L : ℕ} {O : Origin K (samples L) r} {F : Sharp} {Z : Spine.Supply}
    {M : MM.Shapes} {S : MM.Square}

structure Allowance (C : Machine K) (O : Origin K (samples L) r)
    (F : Sharp) (Z : Spine.Supply) (M : MM.Shapes) (S : MM.Square) (i j k q w : ℕ) : Prop where
  machines : Machinery C S i
  roots : Roots C O i
  ledger : Ledger C k q w
  hk : k ≤ j
  basics : basic F i ≤ j
  ops : ∀ x : Sample, x.i = i → innerBill F Z M S x ≤ k
  times : ∀ x : Sample, x.i = i → cost q w (timeBill F Z M S x) ≤ j

theorem allowance (H : Machinery C S i) (R : Roots C O i)
    (ho : (innerCap F Z M S).upper i ≤ k) (ht : charged F Z M S i k ≤ j) :
    ∃ q w, Allowance C O F Z M S i j k q w := by
  obtain ⟨q,w,D,hq,hw⟩ := H.ledger k
  obtain ⟨hb,h⟩ := max_le_iff.mp ht
  obtain ⟨hk,hc⟩ := max_le_iff.mp h
  refine ⟨q,w,H,R,D,hk,hb,?_,?_⟩
  · intro x hx
    exact ((innerCap F Z M S).holds x).trans (hx.symm ▸ ho)
  · intro x hx
    have hz := (timeCap F Z M S).holds x
    rw [hx] at hz
    apply le_trans _ hc
    unfold cost
    gcongr

namespace Allowance

variable (P : Allowance C O F Z M S i j k q w)

def atSize {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : m ≤ n) (he : n ≤ i) : Sample :=
  { K, C, i, n, r := m, L, b := heightAt C O i, hn, hr := hm, len := he,
    rank := h.trans he, count := P.roots.width, loss := P.roots.loss, size := P.roots.size }

include P

theorem length : L ≤ i := by
  have h := P.roots.width
  unfold samples at h
  omega

theorem digitLength : Tiers.digits L ≤ j := by
  have h := (max_le_iff.mp (max_le_iff.mp P.basics).2).1
  have hl := P.length
  apply le_trans _ h
  unfold Tiers.digits Tiers.stride
  gcongr

theorem stride : Tiers.stride L ≤ j :=
  le_trans (Nat.le_mul_of_pos_right _ (show 0 < L+2 by omega)) P.digitLength

theorem margin (d : ℕ) : (policy L d).margin ≤ j := by
  have h := P.stride
  unfold Tiers.stride at h
  simp only [policy]
  have := Nat.mul_le_mul_right (L+4) (show 100 - d*10 ≤ 100 by omega)
  omega

theorem farMargin (J d : ℕ) : (Long.plan J L d).margin ≤ j := by
  have h := P.stride
  unfold Tiers.stride at h
  simp only [Long.plan]
  omega

end Allowance
end WLMI.ThreadBits.Digits
