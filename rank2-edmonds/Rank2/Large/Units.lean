import Rank2.Large.Execute
import Rank2.Large.GuideCost

/-! Monomial accounting for the local tests and rectangular reads. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Trial
open Matrix Module Run Code Scheme Polynomial

variable {d m s q c r f a n w k t N : ℕ} {I J C U B T : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U] [Fintype B] [Fintype T]
  {P : Program d m s q c I J C U B} {u : LevelKernels d m a s T}

namespace Units

theorem power {i j : ℕ} (h : Mono r n a i) : Mono r (n^j) (a^j) (i*j) := by
  unfold Mono
  rw [pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left h j

theorem mat {a b c i j l : ℕ} (hr : 1 ≤ r)
    (hn : Mono r n a i) (hm : Mono r m b j) (hw : Mono r w c l) :
    Mono r (matCost n m w) (a*(b*(c+2)+2)) (i+(j+l)) :=
  by
    have h := hn.mul ((hm.mul (hw.sum (Mono.const r 2) hr)).sum (Mono.const r 2) hr)
    simp only [Nat.max_zero] at h
    exact h

theorem dense {a b i j : ℕ} (hr : 1 ≤ r) (hn : Mono r n a i) (hm : Mono r m b j) :
    Mono r (Dense.cost n m) (a*(22*b+15)) (i+j) :=
  by
    have h := hn.mul ((hm.times 22).sum (Mono.const r 15) hr)
    simp only [Nat.max_zero] at h
    exact h

theorem shrink {i j : ℕ} (hr : 1 ≤ r) (hn : Mono r n 1 i) (hN : Mono r N 1 j) :
    Mono r (Dense.shrinkCost n N) 45 (max (j+i) (i+(j+i))) :=
  (mat hr hN hn (Mono.const r 4)).sum (hn.mul (dense hr hN hn)) hr

theorem tester {i j : ℕ} (hr : 1 ≤ r)
    (ht : Mono r t 1 1) (hn : Mono r n 1 i) (hN : Mono r N 1 j) :
    Mono r (Tester.cost t n N) 117
      (max (max (max (j+i) (i+(j+i))) (i+i)) (1+(max 0 i)*6)) := by
  have h : Mono r (width n) 2 (max 0 i) := (Mono.const r 1).sum hn hr
  exact ((shrink hr hn hN).sum (mat hr hn hn (Mono.const r 4)) hr).sum
    (ht.mul (power h)) hr

theorem detect {a i j l : ℕ} (hr : 1 ≤ r)
    (hf : Mono r f a i) (hn : Mono r n 1 j) (hN : Mono r N 1 l) :
    Mono r (Detect.cost f n N) (a*15) (i+l+j) :=
  by
    have h := (hf.mul hN).mul ((hn.times 10).sum (Mono.const r 5) hr)
    simp only [Nat.max_zero,Nat.mul_one] at h
    exact h

theorem buffered (hr : 1 ≤ r) (hs : Mono r s 1 1592) :
    Mono r (Cache.readCost s) 16 1592 :=
  (hs.scale 10).sum (Mono.const r 6) hr

theorem small (hr : 1 ≤ r) (hs : Mono r s 1 1592)
    (hN : Mono r N 1 3201) : Mono r (Residual.cost N s) 51 4793 :=
  (hN.mul ((buffered hr hs).sum (Mono.const r 30) hr)).sum (Mono.const r 5) hr

theorem direct (hr : 1 ≤ r) (hs : Mono r s 1 1592)
    (hN : Mono r N 1 3201) : Mono r (Residual.directCost N s) 69 4793 :=
  (hN.mul ((buffered hr hs).sum (Mono.const r 2) hr)).add (small hr hs hN)

theorem arrive {v : ℕ} (hr : 1 ≤ r) (hs : Mono r s 1 1592) (hN : Mono r N 1 3201)
    (ha : Mono r a 6 16) (hv : Mono r v 4 0) :
    Mono r (Residual.arriveCost N s a v) 210 4809 := by
  have c := Mono.const r
  have h : Mono r (Residual.sparseW N s a) 123 4809 :=
    hN.mul ((((buffered hr hs).sum (c 4) hr).mul ha).sum (c 3) hr)
  exact ((ha.mul (hv.sum (c 2) hr)).sum h hr).sum (small hr hs hN) hr

theorem materialize (hr : 1 ≤ r) (hN : Mono r N 1 3201)
    (ht : Mono r t 1 6404) : Mono r (Cache.flushCost N t) 53 6404 :=
  ht.sum ((hN.mul hN).scale 52) hr

theorem cap {v : ℕ} (hr : 1 ≤ r) (hN : Mono r N 1 3201) (ht : Mono r t 1 6404)
    (ha : Mono r a 6 16) (hv : Mono r v 4 0) :
    Mono r (Bank.cap N (r^1592) t a v) 332 8013 := by
  have hs := Mono.power r 1592
  have h : Mono r (N/r^1592) 1 1609 := hN.quot hr
  exact ((hN.mul (arrive hr hs hN ha hv)).sum (hN.mul (direct hr hs hN)) hr).sum
    (h.mul (materialize hr hN ht)) hr

end Units
end Rank2.Large.Trial
