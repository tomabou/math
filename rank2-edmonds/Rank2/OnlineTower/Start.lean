import Rank2.OnlineTower.Seed
import Rank2.OnlineTower.Hunt

/-! Converting one complete enumeration into a pair of tower parameters.
The cardinal supplied by the enumerator is used directly as a machine
index. Finiteness and the inverse enumeration occur only in the proof. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

open UniformExtension

theorem shifted [Finite K] {D : K} (h : ¬IsSquare D) :
    ∃ x : K, ¬IsSquare (x^2-D) := by
  by_contra! hh
  let S := {a : K // IsSquare a}
  let f : S → S := fun a => ⟨a.val-D, by
    obtain ⟨t,ht⟩ := a.property
    rw [ht,←pow_two]
    exact hh t⟩
  have hi : Function.Injective f :=
    fun _ _ he => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
  obtain ⟨a,ha⟩ := Finite.surjective_of_injective hi ⟨0,IsSquare.zero⟩
  have hx : a.val = D := sub_eq_zero.mp (congrArg Subtype.val ha)
  exact h (hx ▸ a.property)

structure Starts (p : ℕ) (x : K × K) : Prop where
  root : ∀ t : K, t^2 ≠ x.1 + linear p K*t
  binary : p = 2 → (2:K) = 0
  offset : p ≠ 2 → ¬ IsSquare (x.2^2-x.1)

variable [DecidableEq K]

def raw (p e : ℕ) (z : Vector K q) : Run (K × K) :=
  if p = 2 then
    let y := hunt z (artin e) q le_rfl
    ⟨(y.val,0),y.work+32,y.peak⟩
  else
    let y := hunt z (euler q) q le_rfl
    let r := hunt z (biased q y.val) q le_rfl
    ⟨(y.val,r.val),y.work+r.work+32,max y.peak r.peak⟩

theorem raw_ok (hc : CharP K p) (he : 0 < e) (hq : q = p^e)
    (z : Vector K q) (hz : Function.Bijective z.get) :
    Post (raw p e z) (64+128*q*limit q) 0 (Starts p) := by
  let _ : Fintype K := Fintype.ofEquiv (Fin q) (Equiv.ofBijective z.get hz)
  have hcard : Fintype.card K = q := by
    rw [←Fintype.card_congr (Equiv.ofBijective z.get hz),Fintype.card_fin]
  by_cases hp : p = 2
  · subst p
    have hc' : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
    have h := hunt_ok z hz.2 (artin_ok e) (trace_exists he hq z hz.1)
    rw [raw,ite_eq_left rfl]
    refine ⟨⟨?_,fun _ => hc',fun hf => (hf rfl).elim⟩,?_,h.peak⟩
    · dsimp only [linear,ite_true]
      exact trace_avoids hc' (hcard.trans hq) h.val
    have hle := Nat.le_log_of_pow_le (by decide : 1 < 2) hq.ge
    have hm := Nat.mul_le_mul_left q (show 16*(e+1)+32 ≤ 128*limit q by unfold limit;omega)
    dsimp only
    linarith only [h.work,hm]
  have hc' : ringChar K ≠ 2 := (ringChar.eq K p).trans_ne hp
  have ha := hunt_ok z hz.2 (euler_ok hc' hcard) (FiniteField.exists_nonsquare hc')
  have hb := hunt_ok z hz.2 (biased_ok hc' hcard _) (shifted ha.val)
  rw [raw,ite_eq_right hp]
  refine ⟨⟨?_,fun hf => (hp hf).elim,fun _ => hb.val⟩,?_,max_le ha.peak hb.peak⟩
  · intro t ht
    simp only [linear,hp,ite_false,zero_mul,add_zero,pow_two] at ht
    exact ha.val ⟨t,ht.symm⟩
  have hle : 2 ≤ limit q := by unfold limit;omega
  have hm := Nat.mul_le_mul_left q
    (show (32*limit q+16+32)+(32*limit q+24+32) ≤ 128*limit q by omega)
  dsimp only
  linarith only [ha.work,hb.work,hm]

def first (hc : CharP K p) (he : 0 < e) (hq : q = p^e)
    (z : Vector K q) (hz : Function.Bijective z.get) : Run (Seed K p) :=
  let y := raw p e z
  have h := (raw_ok hc he hq z hz).val
  ⟨⟨y.val.1,y.val.2,h.root,h.binary,h.offset⟩,y.work+16,y.peak⟩

theorem first_cost (hc : CharP K p) (he : 0 < e) (hq : q = p^e)
    (z : Vector K q) (hz : Function.Bijective z.get) :
    (first hc he hq z hz).work ≤ 80+128*q*limit q ∧ (first hc he hq z hz).peak = 0 := by
  have h := raw_ok hc he hq z hz
  exact ⟨by simp only [first]; have := h.work; omega,Nat.eq_zero_of_le_zero h.peak⟩

end Rank2.OnlineTower
