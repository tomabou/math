import Rank2.Prime.Incident

/-! Displace the scalar transfer in a given direction. Vanishing persists after displacement. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil Matrix
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

def point (x : Fin m → K) : Fin m → Ext K := fun i => ind K * inc K (x i)

theorem point_supported (hx : Supported s x) : Supported s (point x) :=
  fun i hi => by simp [point,hx i hi]

theorem point_scales (x : Fin m → K) :
    scales (point x) = ind K • (scales x).map (inc K) := by
  ext i j
  by_cases he : i=j <;> simp [scales,point,he]

def lhs (a : Left m K) (C : Mid m K) (S : Mid m (Ext K)) :=
  moveL (C.map (inc K)) S (a.map (inc K))

def mid (C : Mid m K) (S : Mid m (Ext K)) :=
  advance (C.map (inc K)) S

def rhs (b : Right m K) (C : Mid m K) (S : Mid m (Ext K)) :=
  moveR (C.map (inc K)) S (b.map (inc K))

structure Ray (C D : Mid m K) (S : Mid m (Ext K)) : Prop where
  coeffs : TM S 0 D (D*C*D)
  resolves : Resolves (C.map (inc K)) (ind K • D.map (inc K)) S

theorem ray (C D : Mid m K) : ∃ S, Ray C D S := by
  obtain ⟨S,hs,he⟩ := formal_resolver C D
  exact ⟨S,he,hs⟩

namespace Ray

theorem moved (hr : Ray C (scales x) S) (hv : Vanishes a C b s t) (hx : Supported s x) :
    Vanishes (lhs a C S) (mid C S) (rhs b C S) s 0 := by
  have h := hr.resolves
  rw [←point_scales] at h
  exact hv.extend_shift le_rfl (inc K) (point_supported hx) h 0

theorem left (hr : Ray C D S) (a : Left m K) :
    TM (lhs a C S) a (a*D*C) (a*(D*C*D)*C) := by
  simpa [lhs,moveL] using (TM.const a).add ((TM.mul_left a hr.coeffs).mul_right C)

theorem center (hr : Ray C D S) :
    TM (mid C S) C (C*D*C) (C*(D*C*D)*C) := by
  simpa [mid,advance] using (TM.const C).add ((TM.mul_left C hr.coeffs).mul_right C)

theorem right (hr : Ray C D S) (b : Right m K) :
    TM (rhs b C S) b (C*D*b) (C*(D*C*D)*b) := by
  simpa [rhs,moveR] using (TM.const b).add ((TM.mul_left C hr.coeffs).mul_right b)

end Ray

end Rank2.Prime
