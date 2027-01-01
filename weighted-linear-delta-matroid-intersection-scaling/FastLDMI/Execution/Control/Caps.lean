import FastLDMI.Execution.Control.Primitives
import FastLDMI.Numeric.Dynamic.UpperCode

/-! A cap is held as its root and one bit. Both the square and its doubled value are small even when only one arm is executed. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}

open LDMI.Check Numeric.Dynamic.Doubling

theorem header_safe (q : Cap) (sq : M^2 ≤ 4*n) (h : q.goal ≤ M^2) (k : i ≤ n) :
    Safe (8*n) code (M,i,q.root,q.odd) := by
  let z : Inp := (M,i,q.root,q.odd)
  have small := q.small
  have pos := q.pos
  have root : q.root ≤ M := Nat.mul_self_le_mul_self_iff.mp
    (by simpa only [pow_two] using small.trans h)
  have big : M*M ≤ 4*n := by simpa only [pow_two] using sq
  have lm := Nat.le_mul_self M
  have mm : M ≤ 8*n := by omega
  have r : q.root ≤ 8*n := by omega
  have mr := (Nat.mul_le_mul_left M root).trans big
  have rr := (Nat.mul_le_mul root root).trans big
  have ir : i ≤ 8*n := by omega
  have r₀ := (Safe.copy (b:=8*n) (x:=z)).snd.snd.fst
  have u := r₀.times r₀ r r (show q.root*q.root ≤ 8*n by omega)
  have y := (Safe.copy (b:=8*n) (x:=z)).fst.times r₀ mm r
    (show M*q.root ≤ 8*n by omega)
  have c := (Safe.copy (b:=8*n) (x:=z)).snd.fst
  have e := (Safe.copy (b:=8*n) (x:=z)).snd.snd.snd.boolEq (Safe.flag (a:=true))
  have a : 2 ≤ 8*n := by omega
  have d := (Safe.low (h:=by decide) a).times u a
    (show q.root*q.root ≤ 8*n by omega) (show 2*(q.root*q.root) ≤ 8*n by omega)
  exact (e.branch (fun _ => d) (fun _ => u)).pair
    ((c.le y ir (show M*q.root ≤ 8*n by omega)).branch (fun _ => c) (fun _ => y))

theorem change_safe (q : Cap) (sq : M^2 ≤ 4*n) (h : q.goal ≤ M^2) (k : j ≤ q.goal) :
    Safe (8*n) changeCode (j,q.goal,q.root,q.odd) ∧ Safe (8*n) guardCode j := by
  let z : Inp := (j,q.goal,q.root,q.odd)
  have small := q.small
  have l := Nat.le_self_pow (by decide : 2 ≠ 0) q.root
  have p := q.pos
  have a : 2 ≤ 8*n := by omega
  have r : q.root ≤ 8*n := by omega
  have e := (Safe.copy (b:=8*n) (x:=z)).fst.natEq Safe.copy.snd.fst
    (show j ≤ 8*n by omega) (show q.goal ≤ 8*n by omega)
  have odd := (Safe.copy (b:=8*n) (x:=z)).snd.snd.snd.boolEq (Safe.flag (a:=true))
  have r₀ := (Safe.copy (b:=8*n) (x:=z)).snd.snd.fst
  have v := (Safe.low (h:=by decide) a).times r₀ a r (show 2*q.root ≤ 8*n by omega)
  exact ⟨e.branch (fun _ => odd.branch (fun _ => v.pair Safe.flag) (fun _ => r₀.pair Safe.flag))
    (fun _ => (Safe.low (by omega)).pair Safe.flag),
    Safe.copy.natEq (Safe.low (Nat.zero_le _)) (show j ≤ 8*n by omega) (Nat.zero_le _)⟩

end FastLDMI.Steps.Arithmetic
