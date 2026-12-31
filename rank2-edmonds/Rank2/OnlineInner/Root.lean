import Rank2.Internal.Sizing
import Rank2.Online.Range
import Rank2.Online.Cartesian

/-! The square-root frame width is recovered by integer bisection.
A loose linear bound suffices, since each opening scans all sites. -/
set_option autoImplicit false
namespace Rank2.OnlineInner
open Online Internal Internal.Bridge

def bisect (u : ℕ) : ℕ → ℕ → ℕ → Run ℕ
  | 0,l,_ => .step l 8
  | k+1,l,h =>
    if h ≤ l then .step l 16 else
      let t := (h+l+1)/2
      let r := if t*t ≤ u then bisect u k t h else bisect u k l (t-1)
      .step r.val (r.work+48)

theorem bisect_ok (u k l h : ℕ) (hl : l ≤ Nat.sqrt u) (hh : Nat.sqrt u ≤ h)
    (hk : h ≤ l+k) :
    (bisect u k l h).val = Nat.sqrt u ∧ (bisect u k l h).work ≤ 16+48*k ∧
      (bisect u k l h).peak=0 := by
  induction k generalizing l h with
  | zero =>
    simp only [bisect,Run.step,and_true]
    omega
  | succ k ih =>
    rw [bisect]
    split
    · simp only [Run.step,and_true]
      omega
    simp only [Run.step,← Nat.le_sqrt]
    split
    · have hx := ih ((h+l+1)/2) h (by omega) hh (by omega)
      exact ⟨hx.1,by omega,trivial⟩
    · have hx := ih l ((h+l+1)/2-1) hl (by omega) (by omega)
      exact ⟨hx.1,by omega,trivial⟩

def frame (m : ℕ) := bisect (width m) (width m) 0 (width m)

theorem frame_ok (m : ℕ) : (frame m).val = frames m ∧
    (frame m).work ≤ listCost 1 m ∧ (frame m).peak = 0 := by
  have h := bisect_ok (width m) (width m) 0 (width m)
    (Nat.zero_le _) (Nat.sqrt_le_self _) (by omega)
  exact ⟨h.1,h.2.1.trans ((show 16+48*width m ≤ 128*m+128 by unfold width; omega).trans
    (Listing.listCost_extra _)),h.2.2⟩

@[macro_inline] def openFrame {A B : Wire} {p : Code A B} {m c a : ℕ}
    (e : ∀ k, k = frames m → EC p c a) (hp : AtLeast p m) :
    EC p (c+1) (a+1+1) :=
  EC.prepareEq (fun _ => frame m) (frame_ok m).1 (frame_ok m).2.1 (frame_ok m).2.2 e hp

end Rank2.OnlineInner
