import Rank2.Internal.PeelQuery

/-!
# Locating a failed step

Bisect a failing interval by testing its first half. The first half
and the next interval have total length at most the current length,
so the cost of all multiplier products is linear, even with rounding.
The last row number is obtained by one more paid index dispatch.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase
open History Internal Large Large.Flow
variable {m n k w h h' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {l : Log m K} {g : Gauge K} {W : Wire} {x₀ : W K}
  {raw : Code W (Flat.Weights m)} {val : Line m → Code W Scalar}
  {v : Line m → K} {e : Line m}

namespace Paid

def bisect (val : Line m → Code W Scalar) (e : Line m) :
    ℕ → ℕ → ℕ → Flow (Bench W m) (Bench W m) (Line m)
  | 0, k, _ => label e (row k)
  | i+1, k, n =>
    if n ≤ 1 then label e (row k) else
    (equal val e k (n/2)).bind fun ok =>
      if ok then bisect val e i (k+n/2) (n-n/2) else bisect val e i k (n/2)

def Bad (l : Log m K) (v : Line m → K) (r : Line m) :=
  ∃ o, l.recs r = some o ∧ ¬ (o.ends.eqn (l.raw r)).Holds v

def result (g : Gauge K) (x : W K) (l : Log m K) (v : Line m → K) (w h : ℕ)
    (f : Flow W W (Line m)) := ∃ r, Bad l v r ∧ Holds f (height g) x x r w h

theorem short (hl : l.Sound g h') (he : e ∉ l.flat.live)
    (hf : ¬ Checks l v (jump l.page e k) n) (hn : k+n ≤ 2*m) (ht : n ≤ 1)
    (x : W K) {t : ℕ} (hw : 6*depth m ≤ t) (h : ℕ) :
    result g (bench x l e) l v t h (label e (row k)) := by
  have hn' : n ≠ 0 := by rintro rfl; exact hf (check_zero ..)
  have hn'' : n = 1 := by omega
  subst n
  obtain ⟨o,ho⟩ := located hl (jump_off hl he k)
  exact ⟨_,⟨o,ho,mt (check_one hl ho).mpr hf⟩,
    (label_ok e (row_ok hl x e (k:=k) (by omega))).weaken hw (Nat.zero_le _)⟩

theorem bisect_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (hv : ∀ e, Cost g (val e) x₀ (v e) w h) (i : ℕ) (he : e ∉ l.flat.live)
    (hf : ¬ Checks l v (jump l.page e k) n) (hn : k+n ≤ 2*m) (hi : n ≤ 2^i) :
    result g (bench x₀ l e) l v (i*testW m w+26*n+6*depth m) (testH m h)
      (bisect val e i k n) := by
  induction i generalizing n k with
  | zero =>
    rw [bisect]
    exact short hl he hf hn hi _ (by omega) _
  | succ i ih =>
    rw [bisect]
    split
    next ht => exact short hl he hf hn ht _ (by omega) _
    next ht =>
      have hu := equal_ok hl hr hv he (k:=k) (n:=n/2) (by omega)
      rw [pow_succ] at hi
      by_cases hs : Checks l v (jump l.page e k) (n/2)
      · have hu' : ¬ Checks l v (jump l.page e (k+n/2)) (n-n/2) := by
          rw [jump_add]
          intro hq
          apply hf
          have hu'' := hs.add hq
          rwa [Nat.add_sub_of_le (by omega : n/2 ≤ n)] at hu''
        rw [check_iff.mpr hs] at hu
        obtain ⟨r,hb,hh⟩ := ih hu' (by omega) (by omega)
        exact ⟨_,hb,(hu.bind hh).weaken (by rw [Nat.succ_mul i];omega) (by omega)⟩
      · rw [Bool.eq_false_iff.mpr (mt check_iff.mp hs)] at hu
        obtain ⟨r,hb,hh⟩ := ih hs (by omega) (by omega)
        exact ⟨_,hb,(hu.bind hh).weaken (by rw [Nat.succ_mul i];omega) (by omega)⟩

end Paid
end Rank2.Local.Chase
