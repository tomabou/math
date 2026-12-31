import Rank2.Rules
import Rank2.Height

/-! Scalar programs used for all the linear combinations in a bilinear
algorithm. Integer weights are compiled as repetitions of additions.
They are fixed constants of the chosen finite bilinear formula. -/

set_option autoImplicit false
noncomputable section
namespace Rank2
open Run

variable {K : Type} [Field K] {A : Wire} {g : Gauge K} {w w' b c : ℕ} {d e : K}
    {u v : K} {x : A K} {p q : Code A Scalar}

def Computes [DecidableEq K] (g : Gauge K) (p : Code A Scalar) (x : A K)
    (u : K) (w : ℕ) (d : K) (b : ℕ) : Prop :=
  Meets (p.run (height g) x) u w (b+2) ∧ Fits g d b u

namespace Computes
variable [DecidableEq K]

theorem weaken (hp : Computes g p x u w d b) (hw : w ≤ w') (hb : b ≤ c) :
    Computes g p x u w' d c :=
  ⟨hp.1.weaken hw (Nat.add_le_add_right hb _),hp.2.mono hb⟩

theorem zero (g : Gauge K) (x : A K) (hd : d ≠ 0) (hb : ValidScale g b d) :
    Computes g (.lit false) x 0 1 d b := by
  have hf := Fits.zero g hd hb
  exact ⟨⟨rfl,le_rfl,hf.height_le⟩,hf⟩

theorem one (g : Gauge K) (x : A K) (hd : d ≠ 0) (hb : ValidScale g b d) :
    Computes g (.lit true) x 1 1 d b := by
  have hf := Fits.one g hd hb
  exact ⟨⟨rfl,le_rfl,hf.height_le⟩,hf⟩

theorem add (hp : Computes g p x u w d b) (hq : Computes g q x v w' d b) :
    Computes g (.add p q) x (u+v) (w+(w'+1)) d (b+1) := by
  have hf := hp.2.add hq.2
  exact ⟨Code.op_meets .add hp.1 hq.1 (by omega) (by omega) hf.height_le, hf⟩

theorem sub (hp : Computes g p x u w d b) (hq : Computes g q x v w' d b) :
    Computes g (.sub p q) x (u-v) (w+(w'+1)) d (b+1) := by
  have hf := hp.2.sub hq.2
  exact ⟨Code.op_meets .sub hp.1 hq.1 (by omega) (by omega) hf.height_le, hf⟩

theorem mul (hp : Computes g p x u w d b) (hq : Computes g q x v w' e c) :
    Computes g (.mul p q) x (u*v) (w+(w'+1)) (d*e) (b+c) := by
  have hf := hp.2.mul hq.2
  exact ⟨Code.op_meets .mul hp.1 hq.1 (by omega) (by omega) hf.height_le, hf⟩

theorem divide (hp : Computes g p x u w d b) (hq : Computes g q x v w' e c) :
    ∃ a, Computes g (.divide p q) x (u/v) (w+(w'+2)) a (b+c) := by
  have hev : Arith.div.eval u v = u/v := by by_cases hv : v = 0 <;> simp [Arith.eval, hv]
  obtain ⟨a,hf⟩ := hp.2.div hq.2
  refine ⟨a, ?_,hf⟩
  rw [← hev]
  exact Code.op_meets .div hp.1 hq.1 (by omega) (by omega) (hev ▸ hf.height_le)

end Computes

namespace Code
variable {ι : Type}

def sumList (f : ι → Code A Scalar) : List ι → Code A Scalar
  | [] => lit false
  | i :: l => add (f i) (sumList f l)

def sumF [Fintype ι] (f : ι → Code A Scalar) : Code A Scalar :=
  sumList f Finset.univ.toList

def timesNat (p : Code A Scalar) : ℕ → Code A Scalar
  | 0 => lit false
  | n+1 => add p (timesNat p n)

def times (z : ℤ) (p : Code A Scalar) : Code A Scalar :=
  if z < 0 then sub (lit false) (timesNat p z.natAbs) else timesNat p z.natAbs

def linear [Fintype ι] (a : ι → ℤ) (p : ι → Code A Scalar) : Code A Scalar :=
  sumF fun i => times (a i) (p i)

variable [DecidableEq K]

theorem sumList_computes {f : ι → Code A Scalar} {u : ι → K}
    (l : List ι) (hd : d ≠ 0) (hb : ValidScale g b d)
    (hf : ∀ i, Computes g (f i) x (u i) w d b) :
    Computes g (sumList f l) x (l.map u).sum ((w+1)*l.length+1) d (b+l.length) := by
  induction l with
  | nil => simpa [sumList] using Computes.zero g x hd hb
  | cons i l ih =>
    rw [sumList, List.map_cons, List.sum_cons, List.length_cons, Nat.add_succ]
    apply ((((hf i).weaken le_rfl (Nat.le_add_right b l.length)).add ih)).weaken _ le_rfl
    rw [Nat.mul_succ]
    omega

theorem sumF_computes [Fintype ι] {f : ι → Code A Scalar} {u : ι → K}
    (hd : d ≠ 0) (hb : ValidScale g b d)
    (hf : ∀ i, Computes g (f i) x (u i) w d b) :
    Computes g (sumF f) x (∑ i, u i) ((w+1)*Fintype.card ι+1) d (b+Fintype.card ι) := by
  simpa [sumF] using sumList_computes Finset.univ.toList hd hb hf

theorem timesNat_computes (n : ℕ) (hp : Computes g p x u w d b) :
    Computes g (timesNat p n) x ((n : K)*u) ((w+1)*n+1) d (b+n) := by
  induction n with
  | zero => simpa [timesNat] using Computes.zero g x hp.2.1 hp.2.2.1
  | succ n ih =>
    rw [timesNat, Nat.cast_succ, add_mul, one_mul, add_comm (_ * u), Nat.add_succ]
    apply (((hp.weaken le_rfl (Nat.le_add_right b n)).add ih)).weaken _ le_rfl
    rw [Nat.mul_succ]
    omega

theorem times_computes (z : ℤ) (hp : Computes g p x u w d b) {L : ℕ}
    (hL : z.natAbs ≤ L) :
    Computes g (times z p) x ((z : K)*u) ((w+1)*L+3) d (b+L+1) := by
  have h := timesNat_computes z.natAbs hp
  have hw := Nat.mul_le_mul_left (w+1) hL
  unfold times
  split
  · rename_i hz
    have hh := (Computes.zero g x h.2.1 h.2.2.1).sub h
    rw [zero_sub, ← neg_mul, ← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hz,
      Int.cast_neg, neg_neg] at hh
    exact hh.weaken (by omega) (by omega)
  · rename_i hz
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hz)] at h
    exact h.weaken (by omega) (by omega)

def linCost (w L n : ℕ) := ((w+1)*L+3+1)*n+1

theorem linear_computes [Fintype ι] {f : ι → Code A Scalar} {u : ι → K} {L : ℕ}
    (a : ι → ℤ) (ha : ∀ i, (a i).natAbs ≤ L) (hd : d ≠ 0) (hb : ValidScale g b d)
    (hf : ∀ i, Computes g (f i) x (u i) w d b) :
    Computes g (linear a f) x (∑ i, (a i : K) * u i)
      (linCost w L (Fintype.card ι)) d (b+L+1+Fintype.card ι) := by
  apply sumF_computes hd
  · exact hb.mono (by omega)
  · exact fun i => times_computes _ (hf i) (ha i)
end Code
end Rank2
