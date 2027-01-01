module

public import Delta.Reduction

/-! Size invariants along a single path in the kernel recursion. -/
@[expose] public section

namespace Delta
open Matrix Polynomial View Finset
noncomputable section

def precision (n S : ℕ) := (2*S)/n + 1

structure Limits (r : Rate) (D n m S : ℕ) : Prop where
  pos : 0 < n
  wide : n ≤ m
  narrow : m ≤ 5*n
  lim : 10*n ≤ r.limit
  size : 5*n ≤ D
  room : 3*S+n ≤ D

def fee (p D : ℕ) := p*D*(Nat.clog 2 D+1)
def kcost (p D n : ℕ) := 400*fee p D*n*(Nat.clog 2 n+1)

variable {r : Rate} {D n m S p h a b l : ℕ}

theorem precision_size (hn : 0 < n) (S : ℕ) :
    0 < precision n S ∧ 2*S ≤ n*precision n S ∧ n*precision n S ≤ 2*S+n := by
  unfold precision
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · rw [mul_comm n]
    exact ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

theorem Limits.shrink (e : Limits r D n m S) (ha : 0 < a) (hna : n ≤ 3*a) (han : a ≤ n)
    (hl : 2*l ≤ 3*n) (hal : a ≤ l) {T} (ht : T ≤ S) : Limits r D a l T := by
  obtain ⟨_,_,_,_,_,_⟩ := e
  constructor <;> omega

theorem Limits.smaller (e : Limits r D n m S) (he : 2*l ≤ 3*n) (h : n ≤ l) {T}
    (ht : T ≤ S) : Limits r D n l T := e.shrink e.pos (by omega) le_rfl he h ht

theorem Limits.height (e : Limits r D n m S) (he : h = precision n S) :
    0 < h ∧ h ≤ D ∧ n*h ≤ D ∧ 2*S ≤ n*h := by
  rw [he]
  obtain ⟨hp,ha,hb⟩ := precision_size e.pos S
  have hc := Nat.le_mul_of_pos_left (precision n S) e.pos
  have := e.room
  omega

theorem Limits.approx (e : Limits r D n m S) (p : ℕ) (he : h = precision n S) :
    approxCost p m h ≤ 100*fee p D*n := by
  obtain ⟨_,hd,hn,_⟩ := e.height he
  have hm : m*m*h ≤ (5*n)*(5*n)*h :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul e.narrow e.narrow)
  have hz : m*m*h ≤ 25*n*D := by
    refine hm.trans ?_
    rw [show 5*n*(5*n)*h = 25*n*(n*h) by ring]
    exact Nat.mul_le_mul_left _ hn
  calc
    _ = 4*p*(m*m*h)*(Nat.clog 2 h+1) := by unfold approxCost; ring
    _ ≤ 4*p*(25*n*D)*(Nat.clog 2 D+1) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ hz) (Nat.add_le_add_right (Nat.clog_mono_right 2 hd) 1)
    _ = _ := by unfold fee; ring

theorem Split.kcost (h : Split a b n) (p D : ℕ) :
    Delta.kcost p D a + Delta.kcost p D b + 400*fee p D*n ≤ Delta.kcost p D n :=
  h.cost (400*fee p D)

theorem Limits.local_product (_e : Limits r D n m S) (p : ℕ) :
    14*p*(5*n)*D ≤ 70*fee p D*n := by
  unfold fee
  rw [mul_add (p*D)]
  linarith only [Nat.zero_le (p*D*Nat.clog 2 D*n)]

variable {W F : Type*} [Field F] {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {Γ : View W F}

theorem Limits.mul (e : Limits r D n m S) (f : Fast W F r D p)
    {s : J → ℕ} {t : K → ℕ} {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]}
    (hi : Fintype.card I ≤ 5*n) (hj : Fintype.card J ≤ 5*n) (hk : Fintype.card K ≤ 5*n)
    (hs : mass s ≤ D) (ht : mass t ≤ D) (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) s t) :
    BuildP r Γ (70*fee p D*n) fun w => A w * B w := by
  have := e.pos
  have := e.lim
  exact (f.uneven (by omega) (by omega) e.size hi hj hk hs ht ha hb ba bb).weaken
    (e.local_product p)

end
end Delta
