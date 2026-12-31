import Rank2.Large.ReproColours
import Rank2.Large.MergeBank
import Rank2.Large.Assembly
import Rank2.Large.EngineProof

/-! Uniform access to the procedures used in an outer round. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}

structure Resources (d m r G : ℕ) (R Z : ℕ[X]) where
  core : Trial.Hardware d m r G R Z
  shared : MergeBank d r Z
  thin : Online.Ordinal.Thin (r^8)
  square : Online.Ordinal.Square (r^8)
  eliminate : Online.Ordinal.Eliminate (r^8) G

def Resources.full (u : Resources d m r G R Z) :
    Scheme (r^3201) (r^7205) (r^3202) (G*(4*r^3201)) :=
  Scheme.ofOrdinal u.core.square u.core.eliminate u.core.enough (k := 3201) (z := 7203)
    (by decide) (by decide)

theorem resources (hs : Reach.Structure) (hr : Reach.Speed) (hm : Merge.ManySpeed 2 (1/4)) :
    ∃ Q l G R Z, ∀ r ≥ Q, ∀ d m, width m ≤ r^3200 →
      l*((width m)^2 + r^33) ≤ d → Nonempty (Resources d m r G R Z) := by
  obtain ⟨q₀,h₀⟩ := Online.Ordinal.thin_family
  obtain ⟨q₁,h₁⟩ := Online.Ordinal.square_family
  obtain ⟨q₂,G,h₂⟩ := Online.Ordinal.elimination_family
  obtain ⟨q₃,l₃,Z,h₃⟩ := MergeBank.family hm
  obtain ⟨l₄,t,R,h₄⟩ := testers hr
  refine ⟨2000+q₀+q₁+q₂+q₃+t,l₃+l₄,G,R,Z,?_⟩
  intro r hr d m hm hd
  have hle : r ≤ r^8 := Nat.le_self_pow (by decide) _
  have hd₃ : l₃*r^33 ≤ d := (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.le_add_left ..)).trans hd
  have hd₄ : l₄*(width m)^2 ≤ d := (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_right ..)).trans hd
  obtain ⟨c⟩ := h₃ r (by omega) d hd₃
  obtain ⟨q⟩ := h₄ d m hd₄
  refine ⟨⟨by omega,hm,h₀ r (by omega),h₁ r (by omega),h₂ r (by omega),
    t,by omega,q,c.localCalls,hs⟩,c,h₀ _ (by omega),h₁ _ (by omega),h₂ _ (by omega)⟩

namespace Resources
variable (u : Resources d m r G R Z)

include u in
omit [DecidableEq I] [Online.Address I] in
theorem dimensions (hi : Fintype.card I ≤ 4*width m) :
    Paint.Dimensions (r^8) I (Line m) := by
  have hr := u.core.large
  have hm : width m ≤ (r^8)^400 := by rw [← pow_mul]; exact u.core.length
  refine ⟨hr.trans (Nat.le_self_pow (by decide) _),hi.trans (Nat.mul_le_mul (by decide) hm),?_⟩
  rw [line_size,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.le_add_left ..).trans hm)

def colours (_u : Resources d m r G R Z) (_hi : Fintype.card I ≤ 4*width m) : Assemble.Catalog I (Line m) :=
  Assemble.catalogAt (r^8)

theorem colours_ok (hi : Fintype.card I ≤ 4*width m) :
    Assemble.Valid (r^8) G (u.colours hi) :=
  Assemble.catalogAt_ok (u.dimensions hi) u.thin u.square u.eliminate

end Resources
end Rank2.Large.Batch
