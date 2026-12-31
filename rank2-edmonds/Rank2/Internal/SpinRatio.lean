import Rank2.Internal.SpinKeep
import Rank2.Internal.Ratios

/-! Recover the three equalities on the unshifted surface by comparing
the observed edge ratios. Fixed nonvanishing endpoint entries are
chosen only in this proof and are preserved by the sampling criterion. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Plain (Ix)
open Polynomial
open Rank2.Prime (clean Edge H gap)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {M : Surface m K} {s : Fin 6 → Fin m} {u v t : K}
    {z : Fin samples → K}

theorem Clear.H (h : Clear M s u v t) (hn : Ready (step₂ M s u v t)) (i j : Fin m) :
    let y := carry M s u v i j
    At (PowerF.interpreted y (second.sig 6 7)) ((PowerF.interpreted y second.base)^3)
      t (Rank2.Prime.H (clean (W (step₂ M s u v t))) i j) := by
  dsimp only
  rw [At,eval_pow,hn.signal]
  exact ⟨pow_ne_zero 3 (h.second_fits i j).valid,
    (h.sig true i j).trans (mul_comm _ _)⟩

theorem Clear.gap (h : Clear M s u v t) (hn : Ready (step₂ M s u v t))
    (i j : Fin m) (a b : Ix) (ha : rawT (step₂ M s u v t) j a ≠ 0)
    (hb : rawT (step₂ M s u v t) i b ≠ 0) :
    let y := carry M s u v i j
    At (PowerF.interpreted y (second.mark 6 7 a b))
      (PowerF.interpreted y second.base * PowerF.interpreted y (second.tag 7 a) *
        PowerF.interpreted y (second.tag 6 b)) t (Rank2.Prime.gap (clean (W (step₂ M s u v t))) i j) := by
  let y := carry M s u v i j
  let N := step₂ M s u v t
  have hd : second.base.atValue y t ≠ 0 := (h.second_fits i j).valid
  have he : (second.tag 7 a).atValue y t = second.base.atValue y t ^ 2 * rawT N j a :=
    (h.second_fits i j).tag 7 a
  have hf : (second.tag 6 b).atValue y t = second.base.atValue y t ^ 2 * rawT N i b :=
    (h.second_fits i j).tag 6 b
  have hg : (second.mark 6 7 a b).atValue y t = second.base.atValue y t ^ 5 *
      rawD N i j a b := h.mark true i j a b
  dsimp only
  rw [At,eval_mul,eval_mul]
  change second.base.atValue y t * (second.tag 7 a).atValue y t *
    (second.tag 6 b).atValue y t ≠ 0 ∧ (second.mark 6 7 a b).atValue y t =
      Rank2.Prime.gap (clean (W N)) i j * (second.base.atValue y t *
        (second.tag 7 a).atValue y t * (second.tag 6 b).atValue y t)
  rw [he,hf,hg,Ready.mark (M := N) hn]
  exact ⟨mul_ne_zero (mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ hd) ha))
    (mul_ne_zero (pow_ne_zero _ hd) hb),by ring⟩

theorem equal (hi : Function.Injective z) (hm : Ready M)
    (hp : ∀ x, Picked M s u v (z x)) (hn : ∀ x, Ready (step₂ M s u v (z x))) :
    Equal (clean (W M)) (fun x => clean (W (step₂ M s u v (z x)))) := by
  have hz : step₂ M s u v 0 = M := turn_zero M s u v true
  have hh : Ready (step₂ M s u v 0) := by rwa [hz]
  have h₀ := clear_zero M s u v
  apply interpolate hi
  · intro i j
    let y := carry M s u v i j
    have h₁ := ((second.sig 6 7).degree_le y).trans (second_deg.sig 6 7)
    have h₂ := (second.base.degree_le y).trans second_deg.den
    refine ⟨_,_,h₁.trans (by decide),?_,?_,fun x => (hp x).clear.H (hn x) i j⟩
    · rw [natDegree_pow]
      exact (Nat.mul_le_mul_left 3 h₂).trans (by decide)
    · simpa only [hz] using h₀.H hh i j
  · intro i j
    obtain ⟨a,ha⟩ := hm.tag j
    obtain ⟨b,hb⟩ := hm.tag i
    let y := carry M s u v i j
    have h₁ := ((second.mark 6 7 a b).degree_le y).trans (second_deg.mark 6 7 a b)
    have h₂ := (second.base.degree_le y).trans second_deg.den
    have h₃ := ((second.tag 7 a).degree_le y).trans (second_deg.tag 7 a)
    have h₄ := ((second.tag 6 b).degree_le y).trans (second_deg.tag 6 b)
    refine ⟨_,_,h₁,?_,?_,fun x => (hp x).clear.gap (hn x) i j a b
      ((hp x).tag true j a ha) ((hp x).tag true i b hb)⟩
    · exact natDegree_mul_le.trans (Nat.add_le_add
        (natDegree_mul_le.trans (Nat.add_le_add h₂ h₃)) h₄)
    · simpa only [hz] using h₀.gap hh i j a b (by rwa [hz]) (by rwa [hz])

end Rank2.Internal.Sack.Spin

