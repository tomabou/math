import Rank2.Internal.Catch

/-! Two ledgers at one absolute point. The first is the original
central matrix and the second is the two-port table. Their height
bounds restart from the absolute coordinates at every update. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil Surface
open Bridge (Twin Limit spike)

variable {m d L b h j : ℕ} {K : Type} [Field K] {g : Gauge K}
    {A C S R M N : Mid m K} {t : K} {c x : Fin m → K}
    {k r : Fin m} {Y : Twin m L K}

def scaled (Y : Twin m L K) (l : Fin L) (r : Fin m) (v t : K) : Twin m L K :=
  ⟨Function.update Y.u r t,Function.update Y.v r (v*t),
    Y.D.record l r (t-Y.u r),Y.E.record l r (v*t-Y.v r)⟩

structure Limits (g : Gauge K) (b h j : ℕ) (A C : Mid m K) (c : Fin m → K)
    (k : Fin m) : Prop where
  bounds : 2*b+3 ≤ h
  coords : Stage.Bounded g b c
  nonzero : ∀ i ∈ leaves k, c i ≠ 0
  top : Limit g b h j 0 A 0
  raw : Limit g b h j 0 C 0

structure Records (g : Gauge K) (b h j : ℕ) (A C : Mid m K) (c : Fin m → K)
    (k : Fin m) (Y : Twin m L K) (S R : Mid m K) : Prop where
  limits : Limits g b h j A C c k
  upper : Resolves A (scales Y.v) S
  lower : Resolves C (scales Y.u) R
  scale : Y.v = amp Y.u c
  upperEq : Y.E.flat = point 0 A S 0
  lowerEq : Y.D.flat = point 0 C R 0
  lowU : Stage.Bounded g h Y.u
  lowV : Stage.Bounded g h Y.v
  lowD : Low g (Book.factorH j) (Ledger m L) Y.D.pack
  lowE : Low g (Book.factorH j) (Ledger m L) Y.E.pack

namespace Records

variable (hy : Records g b h j A C c k Y S R)
include hy

theorem sizes : b ≤ h ∧ h ≤ j ∧ 2 ≤ j ∧ j ≤ Book.factorH j := by
  have := hy.limits.bounds
  have := hy.limits.top.diff
  exact ⟨by omega,by omega,by omega,le_max_left ..⟩

theorem height : h ≤ Book.factorH j := hy.sizes.2.1.trans hy.sizes.2.2.2

theorem upperH : Small g j Y.E.flat := by
  rw [hy.upperEq]; exact hy.limits.top.point hy.lowV hy.upper

theorem lowerH : Small g j Y.D.flat := by
  rw [hy.lowerEq]; exact hy.limits.raw.point hy.lowU hy.lower

theorem middleA : Y.E.flat.mid = advance A S := by rw [hy.upperEq]; rfl

theorem middleC : Y.D.flat.mid = advance C R := by rw [hy.lowerEq]; rfl

theorem reset : Records g b h j A C c k Y.reset S R :=
  ⟨hy.limits,hy.upper,hy.lower,hy.scale,(Book.blank_flat _ _).trans hy.upperEq,
    (Book.blank_flat _ _).trans hy.lowerEq,hy.lowU,hy.lowV,
    (Book.low_blank hy.lowerH hy.sizes.2.2.1 L).mono hy.sizes.2.2.2,
    (Book.low_blank hy.upperH hy.sizes.2.2.1 L).mono hy.sizes.2.2.2⟩

theorem delta (r : Fin m) (t : K) : c r*t - Y.v r = c r*(t-Y.u r) := by
  rw [hy.scale,mul_sub]; rfl

theorem coeff [DecidableEq K] (ht : Rank2.height g t ≤ b) (r : Fin m) :
    Rank2.height g (c r*t) ≤ h :=
  (height_op .mul (hy.limits.coords r) ht).trans (by have := hy.limits.bounds; omega)

theorem diffs [DecidableEq K] (ht : Rank2.height g t ≤ b) (r : Fin m) :
    Rank2.height g (t-Y.u r) ≤ j ∧ Rank2.height g (c r*t-Y.v r) ≤ j := by
  have := hy.limits.top.diff
  have := hy.limits.bounds
  exact ⟨(height_op .sub ht (hy.lowU r)).trans (by omega),
    (height_op .sub (hy.coeff ht r) (hy.lowV r)).trans (by omega)⟩

theorem change [DecidableEq K] {l : Fin L} (hl : Y.Vacant l) (ht : Rank2.height g t ≤ b)
    (hm : Resolves (advance A S) (scales (spike r (c r*(t-Y.u r)))) M)
    (hn : Resolves (advance C R) (scales (spike r (t-Y.u r))) N) :
    ∃ S' R', Records g b h j A C c k (scaled Y l r (c r) t) S' R' ∧
      advance A S' = advance (advance A S) M ∧ advance C R' = advance (advance C R) N := by
  rw [← hy.delta] at hm
  have ha := Bridge.update_resolves hy.upper hm
  have hc := Bridge.update_resolves hy.lower hn
  have hd := hy.diffs ht r
  refine ⟨_,_,⟨hy.limits,ha,hc,?_,?_,?_,Twin.Holds.bounded_update hy.lowU (ht.trans hy.sizes.1) r,
    Twin.Holds.bounded_update hy.lowV (hy.coeff ht r) r,?_,?_⟩,
    (advance_compose ..).symm,(advance_compose ..).symm⟩
  · funext i
    by_cases hi : i = r <;> simp [scaled,hi,hy.scale,amp]
  · simp only [scaled,Book.flat_record hl.2,hy.upperEq,Surface.update_point hm]
  · simp only [scaled,Book.flat_record hl.1,hy.lowerEq,Surface.update_point hn]
  · exact Book.low_record hy.lowD (Book.factors_low hy.lowerH hd.1 r)
  · exact Book.low_record hy.lowE (Book.factors_low hy.upperH hd.2 r)

end Records
end Rank2.Internal.Star
