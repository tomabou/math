import Rank2.Prime.Atomic
import Rank2.Internal.PrimeContract

/-! A finite composition of bounded searches. A tariff bounds both the work and the increase of height in a single round. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}

def allowance : ℕ := 1048576
def area (m : ℕ) := m*m+m+1

structure Tariff (m : ℕ) where
  time : ℕ
  raise : ℕ → ℕ
  work : area m * allowance ≤ time
  bits : ∀ h, Atomic.roof allowance h ≤ raise h

namespace Tariff
variable (T : Tariff m)

theorem positive : 0 < T.time :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) (show 0 < allowance by decide)) T.work

theorem large : allowance ≤ T.time :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans T.work

theorem size (h : ℕ) : h ≤ T.raise h :=
  (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (show 0 < allowance by decide)).trans (T.bits h))

def horizon (n h : ℕ) := T.raise^[n] h

@[simp] theorem horizon_zero (h : ℕ) : T.horizon 0 h = h := rfl
@[simp] theorem horizon_one (h : ℕ) : T.horizon 1 h = T.raise h := rfl

theorem slope (h : ℕ) : Monotone fun n => T.horizon n h := by
  apply monotone_nat_of_le_succ
  intro n
  dsimp only [horizon]
  rw [Function.iterate_succ_apply']
  apply T.size

theorem wide (n h : ℕ) : h ≤ T.horizon n h := T.slope h (Nat.zero_le n)

theorem horizon_add (l n h : ℕ) : T.horizon (l+n) h = T.horizon n (T.horizon l h) := by
  rw [Nat.add_comm]; exact Function.iterate_add_apply .. 

def limit (n : ℕ) := n*T.time
@[simp] theorem limit_zero : T.limit 0 = 0 := zero_mul _
@[simp] theorem limit_one : T.limit 1 = T.time := one_mul _
theorem limit_add (l n : ℕ) : T.limit (l+n) = T.limit l + T.limit n := Nat.add_mul ..

end Tariff

variable {T : Tariff m} {p : Code A B} {R : B K → Prop} {S : D K → Prop}

def Billed (T : Tariff m) (g : Gauge K) (h n : ℕ) (p : Code A B) (x : A K) (y : B K) :=
  Cost g p x y (T.limit n) (T.horizon n h)
def Executes (T : Tariff m) (g : Gauge K) (h n : ℕ) (p : Code A B) (x : A K) (R : B K → Prop) :=
  Yields g p x R (T.limit n) (T.horizon n h)

namespace Billed

theorem first (T : Tariff m) (hc : Cost g p x y w l) (hw : w ≤ T.time) (hh : l ≤ T.raise h) :
    Billed T g h 1 p x y := by
  rw [Billed,T.limit_one]; exact hc.weaken hw hh

theorem static (T : Tariff m) (hl : Low g h A x) (he : val p x = y) (hw : cap p ≤ allowance) :
    Billed T g h 1 p x y :=
  first T (Atomic.cost hl hw he) T.large (T.bits h)

theorem mono (hc : Billed T g h n p x y) (hn : n ≤ N) : Billed T g h N p x y :=
  Cost.weaken hc (Nat.mul_le_mul_right _ hn) (T.slope _ hn)

theorem low (hc : Billed T g h n p x y) : Low g (T.horizon n h) B y := Cost.low hc

theorem gives (hc : Billed T g h n p x y) (hy : R y) : Executes T g h n p x R :=
  ⟨y,hc,hy⟩

theorem seq {q : Code B D} {u : D K}
    (hc : Billed T g h n p x y) (hd : Billed T g (T.horizon n h) l q y u) :
    Billed T g h (n+l) (.seq p q) x u := by
  rw [Billed,T.limit_add,T.horizon_add]
  exact (Cost.seq hc hd).weaken le_rfl (max_le (T.wide ..) le_rfl)

end Billed

namespace Executes

theorem first (T : Tariff m) (hc : Yields g p x R w l) (hw : w ≤ T.time) (hh : l ≤ T.raise h) :
    Executes T g h 1 p x R := by
  rw [Executes,T.limit_one]; exact hc.weaken hw hh

theorem mono (hc : Executes T g h n p x R) (hn : n ≤ N) : Executes T g h N p x R :=
  Yields.weaken hc (Nat.mul_le_mul_right _ hn) (T.slope _ hn)

theorem imp {U : B K → Prop} (hc : Executes T g h n p x R) (he : ∀ y, R y → U y) :
    Executes T g h n p x U := Yields.imp hc he

theorem seq {q : Code B D} (hp : Executes T g h n p x R)
    (hq : ∀ y, R y → Low g (T.horizon n h) B y → Executes T g (T.horizon n h) l q y S) :
    Executes T g h (n+l) (.seq p q) x S := by
  obtain ⟨y,he,hy⟩ := hp
  rw [Executes,T.limit_add,T.horizon_add]
  exact (Yields.seq he (hq y hy he.low)).weaken le_rfl (max_le (T.wide ..) le_rfl)

theorem keep {q : Code (Both A B) D} (hp : Executes T g h n p x R)
    (hq : ∀ y, R y → Low g (T.horizon n h) B y → Executes T g (T.horizon n h) l q (x,y) S) :
    Executes T g h (n+l) (.keep p q) x S := by
  obtain ⟨y,he,hy⟩ := hp
  rw [Executes,T.limit_add,T.horizon_add]
  exact (Yields.keep he (hq y hy he.low)).weaken le_rfl (max_le (T.wide ..) le_rfl)

theorem via {q : Code B D} (hp : Cost g p x y 0 h) (hq : Executes T g h n q y S) :
    Executes T g h n (.seq p q) x S := by
  simpa only [Executes,zero_add,max_eq_right (T.wide ..)] using Yields.seq hp hq

theorem cond {q r : Code A B} {t : Code A Flag} {P : Prop}
    (ht : Tests g t x P w l)
    (hw : w+1 ≤ T.time) (hh : l ≤ T.raise h)
    (hq : P → Executes T g h n q x R) (hr : ¬P → Executes T g h n r x R) :
    Executes T g h (1+n) (.cond t q r) x R := by
  rw [Executes,T.limit_add,T.limit_one]
  exact (Yields.cond ht hq hr).weaken (by omega)
    (max_le (hh.trans (T.slope _ (Nat.le_add_right 1 n))) (T.slope _ (Nat.le_add_left n _)))

theorem seek {I : Type} [Fintype I] [Online.Numbered I] {p : I → Code A Flag} {q : I → Code A B} {r : Code A B}
    {P : I → Prop} (hp : ∀ i, Tests g (p i) x (P i) w l)
    (hw : Fintype.card I * (w+1) ≤ T.time) (hh : l ≤ T.raise h)
    (hq : ∀ i, P i → Executes T g h n (q i) x R) (hr : (∀ i, ¬P i) → Executes T g h n r x R) :
    Executes T g h (1+n) (Frag.seek p q r) x R := by
  have he : 1 ≤ 1+n := Nat.le_add_right ..
  have hl := T.slope h (Nat.le_add_left n 1)
  rw [Executes,T.limit_add,T.limit_one]
  exact (Yields.seek (h := T.horizon (1+n) h)
      (fun i => (hp i).weaken le_rfl (hh.trans (T.slope _ he)))
      (fun i hi => Yields.weaken (hq i hi) le_rfl hl)
      (fun ha => Yields.weaken (hr ha) le_rfl hl)).weaken (Nat.add_le_add_right hw _) le_rfl

end Executes

end Rank2.Prime
