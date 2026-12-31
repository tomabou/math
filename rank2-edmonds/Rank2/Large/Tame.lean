import Rank2.Large.ScaledProgram

/-! Polynomial envelopes of the elementary numerical bounds. The
number of dense operations in each nested expression is fixed. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Tame
open Matrix Module Run Code Scheme Polynomial

variable {α : Type} {L m n h b c v d f q t z H G N W F T D : α → ℕ}

theorem hull (hu : Poly L n) (hv : Poly L b) :
    Poly L (fun a => max (n a) (b a)) :=
  (hu.add hv).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem power (hu : Poly L n) (k : ℕ) : Poly L (fun a => n a ^ k) := by
  obtain ⟨P,hP⟩ := hu
  exact ⟨P^k,fun a => by rw [Polynomial.eval_pow]; exact Nat.pow_le_pow_left (hP a) _⟩

theorem stages (hn : Poly L n) (hH : Poly L H) (hG : Poly L G)
    (hb : Poly L b) (k : ℕ) : Poly L (fun a => roof (n a) (H a) (G a) (b a) k) := by
  induction k with
  | zero => exact hb
  | succ k ih =>
    have hi := hn.inverse ih
    have hp := hn.product hH ih ih
    have hg := ((Poly.const L 4).mul hn).gauss ih hG
    exact ((((hp.add hi).add hg).add ih).add ih).add (Poly.const L 5)

theorem chart (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => chartBound (n a) (b a)) := by
  have h₂ := Poly.const L 2
  exact (h₂.add (hn.times (hn.times hb (hn.inverse hb)) h₂)).add (Poly.const L 3)

theorem scalar (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => Residual.scalarH (n a) (b a)) :=
  hn.times (chart hn hb) hb

theorem store (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => Residual.storeH (n a) (b a)) :=
  ((Poly.const L 2).mul (scalar hn hb)).add (Poly.const L 7)

theorem read (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => Cache.readH (n a) (b a)) :=
  (hb.add (hn.times hb hb)).add (Poly.const L 3)

theorem residual (hn : Poly L n) (hc : Poly L c) (hb : Poly L b) :
    Poly L (fun a => Residual.peak (n a) (c a) (b a)) := by
  have hs := store hn hb
  exact ((read hn hs).add ((hs.add (hn.product hc hs hs)).add (Poly.const L 3))).add hs

theorem arrive (hn : Poly L n) (hc : Poly L c) (hb : Poly L b) :
    Poly L (fun a => Residual.arriveH (n a) (c a) (b a)) := by
  have hp := (hn.volume (scalar hn hb)).add (read hn (store hn hb))
  have hs := ((hp.add (hn.volume hb)).add hn).add (Poly.const L 2)
  exact (hb.add hs).add (residual hn hc hb)

theorem dense (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => Dense.peak (n a) (b a)) :=
  ((Poly.const L 4).mul (scalar hn hb)).add (Poly.const L 7)

theorem guide (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => Zones.guideH (n a) (b a)) :=
  (dense hn hb).add (((Poly.const L 3).mul (scalar hn hb)).add (Poly.const L 5))

theorem test (P : ℕ[X]) (hd : Poly L d) (hb : Poly L b) (hh : Poly L h)
    (hn : Poly L n) (hN : Poly L N) :
    Poly L (fun a => Tester.peak P (d a) (b a) (h a) (n a) (N a)) :=
  (dense hN hh).add (Poly.eval P (((hb.add hh).add hd).add hn))

theorem detect (hn : Poly L n) (hb : Poly L b) (hc : Poly L c) :
    Poly L (fun a => Detect.peak (n a) (b a) (c a)) :=
  (hn.mul ((hb.add hc).add (Poly.const L 5))).add (Poly.const L 2)

theorem judge (P : ℕ[X]) (hd : Poly L d) (hb : Poly L b) (hh : Poly L h)
    (hn : Poly L n) (hN : Poly L N) (hH : Poly L H) (hG : Poly L G) :
    Poly L (fun a => judgeH P (d a) (b a) (h a) (n a) (N a) (H a) (G a)) := by
  have hv := test P hd hb hh hn hN
  exact ((hv.add (detect hn hh hv)).add (stages hn hH hG hv 6)).add (stages hn hH hG hh 1)

theorem send (hN : Poly L N) (hn : Poly L n) (hH : Poly L H) (hD : Poly L D)
    (hc : Poly L c) (hb : Poly L b) :
    Poly L (fun a => Bank.sendH (N a) (n a) (H a) (D a) (c a) (b a)) :=
  hull (stages hn hH hD ((chart hN hb).add hb) 7) (arrive hN hc hb)

theorem increment (hn : Poly L n) (hb : Poly L b) :
    Poly L (fun a => Row.increment (n a) (b a)) :=
  (hn.volume hb).add hn

theorem reporter (P : ℕ[X]) (hd : Poly L d) (hb : Poly L b) (hh : Poly L h)
    (hn : Poly L n) (hN : Poly L N) (hH : Poly L H) (hG : Poly L G) (hc : Poly L c) :
    Poly L (fun a => Reporter.upper P (d a) (b a) (h a) (n a) (N a) (H a) (G a) (c a)) := by
  have h₂ := Poly.const L 2
  have ha := ((test P hd hb hh hn hN).add hh).add h₂
  have hx := hc.add (increment hn (stages hn hH hG ha 7))
  exact ((ha.add (detect hn (hc.add h₂) ha)).add (stages hn hH hG ((ha.add hc).add h₂) 8)).add
    (detect hn (hx.add h₂) hh)

theorem contact (P Q : ℕ[X]) (hd : Poly L d) (hb : Poly L b) (hh : Poly L h)
    (hz : Poly L z) (hn : Poly L n) (hH : Poly L H) (hG : Poly L G) (hN : Poly L N) :
    Poly L (fun a => Site.pointPeak P Q (d a) (b a) (h a) (z a) (n a)
      (H a) (G a) (b a) (N a)) := by
  have he := (((hh.add (stages hn hH hG hh 22)).add (read hN (store hN hb))).add (scalar hN hb))
  have hv := test Q hd hb he hz hN
  have hp := stages hn hH hG ((hv.add he).add (Poly.const L 2)) 49
  have hq := Poly.eval P (((hb.add hp).add hn).add (Poly.const L 3))
  exact hull he ((hv.add (detect hz he hv)).add (hp.add hq))

end Rank2.Large.Tame
