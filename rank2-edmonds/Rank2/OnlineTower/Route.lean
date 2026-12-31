import Rank2.OnlineTower.Arrays
import Rank2.OnlineTower.Scalar

/-! Run the generic compressed solver at the top of a tower. Every
recursive call is made over an actual field with a decidable equality
test. The one-level tariff converts its work into base-field work. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineTower
open Online UniformDense
variable {K : Type} [Field K] {p e d m q w k : ℕ}

open Assembly OnlineExtension

theorem capacity_zero (ha : q ≤ d) (hb : d ≤ q ^ (2^0 : ℕ)) : q = d :=
  Nat.le_antisymm ha (by simpa using hb)

theorem capacity_step (hb : d ≤ q ^ (2^(k+1) : ℕ)) :
    d ≤ (min d (q*q)) ^ (2^k : ℕ) := by
  rcases le_total d (q*q) with h|h
  · rw [min_eq_left h]
    exact Nat.le_self_pow (by positivity) _
  rw [min_eq_right h,←sq,←pow_mul,←pow_succ']
  exact hb

/-- Buffer and alphabet setup are already at the current level, so
the scalar tariff applies only to the child call. The fixed allowance
pays for setting up the new field operations and the call frame. -/
def charge [DecidableEq K] {u v : K} [Fact (∀ x : K, x^2 ≠ u+v*x)]
    (_cert : Scalar.Rates u v Scalar.tariff) {α β γ : Type} (a : Run α) (x : Run β) (r : Run γ) : Run γ :=
  ⟨r.val,a.work+x.work+65536+Scalar.tariff*r.work,max a.peak (max x.peak r.peak)⟩

def route (d m p : ℕ) (f : OnlineExtension.Solver d m) :
    (k : ℕ) → ∀ {K : Type} [Field K] [DecidableEq K] [Finite K],
      (q : ℕ) → q ≤ d → d ≤ q^(2^k : ℕ) → Seed K p → Vector K q → Buf m K →
        Run (ℕ × Support m)
  | 0, K, _, _, _, _, ha, hb, _, z, X =>
    let r := f (fun _ : K => 0) (z.cast (capacity_zero ha hb)) X
    ⟨r.val,r.work+32,r.peak⟩
  | k+1, K, _, _, _, q, _, hb, s, z, X =>
    if h : q = d then
      let r := f (fun _ : K => 0) (z.cast h) X
      ⟨r.val,r.work+32,r.peak⟩
    else
      let a := s.alphabet d z
      let x := s.transfer X
      letI : Finite s.Up := s.upFinite
      let r := route d m p f k (min d (q*q)) (min_le_left _ _) (capacity_step hb)
        s.next a.val x.val
      charge (Scalar.rates s.D (UniformExtension.linear p _)) a x r
termination_by structural k => k

def bound (d m w k : ℕ) := 131072^k * (64*(1+d+m^2+w))

theorem charge_cost [DecidableEq K] {u v : K} [Fact (∀ x : K, x^2 ≠ u+v*x)]
    {cert : Scalar.Rates u v Scalar.tariff} {α β γ : Type} {a : Run α} {x : Run β} {r : Run γ}
    (ha : a.work ≤ 37*d+9) (hx : x.work ≤ 732*m^2+83) (hr : r.work ≤ bound d m w k) :
    (charge cert a x r).work ≤ bound d m w (k+1) := by
  have hp := Nat.le_mul_of_pos_left (64*(1+d+m^2+w)) (by positivity : 0 < 131072^k)
  unfold bound at *
  rw [pow_succ',mul_assoc]
  simp only [charge,Scalar.tariff]
  omega

theorem route_ok {f : OnlineExtension.Solver d m} {peak : ℕ → ℕ} {full : Bool}
    (hf : OnlineExtension.Solves f full w peak) (k : ℕ) :
    ∀ {K : Type} [Field K] [DecidableEq K] [Finite K]
      (q : ℕ) (ha : q ≤ d) (hb : d ≤ q^(2^k : ℕ)) (s : Seed K p)
      (z : Vector K q) (_hz : Function.Injective z.get) (B : Basic m K),
      Post (route d m p f k q ha hb s z B.buf) (bound d m w k) (peak 0) (Keeps full B) := by
  induction k with
  | zero =>
    intro K _ _ _ q ha hb s z hz B
    have eq := capacity_zero ha hb
    subst q
    have h := hf.special z B hz
    rw [route]
    refine ⟨h.val,?_,h.peak⟩
    change (f (fun _ : K => 0) z B.buf).work+32 ≤ _
    have := h.work
    simp only [bound,pow_zero,one_mul]
    omega
  | succ k ih =>
    intro K _ _ _ q ha hb s z hz B
    rw [route]
    split
    · next he =>
      subst q
      have h := hf.special z B hz
      refine ⟨h.val,?_,h.peak⟩
      change (f (fun _ : K => 0) z B.buf).work+32 ≤ _
      exact (Nat.add_le_add_right h.work 32).trans (le_trans
        (show w+32 ≤ 64*(1+d+m^2+w) by omega)
        (Nat.le_mul_of_pos_left _ (by positivity)))
    let _ : Finite s.Up := s.upFinite
    have a := s.alphabet_ok d z hz
    have x := s.transfer_ok B
    have r := ih (min d (q*q)) (min_le_left _ _) (capacity_step hb) s.next
      (s.alphabet d z).val a.val (B.map (algebraMap K s.Up))
    rw [←x.val] at r
    refine ⟨descend r.val,charge_cost a.work x.work r.work,?_⟩
    exact max_le (a.peak.trans (Nat.zero_le _)) (max_le (x.peak.trans (Nat.zero_le _)) r.peak)

end Rank2.OnlineTower
