import Rank2.Prime.WordBits
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Projecting an additive solution in characteristic two onto the prime field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

theorem field_projection (ht : (2:K) = 0) : ∃ φ : K →+ ZMod 2, φ 1 = 1 := by
  let : Module (ZMod 2) K := AddCommGroup.zmodModule
    (fun x : K => by rw [two_smul,←two_mul,ht,zero_mul])
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero (α := K))
  exact ⟨f.toAddMonoidHom,hf⟩

theorem field_circle {V : Type} {E : V → V → Prop} {f : V → V → K}
    (hg : Naji.Prime E) (hc : Naji.Circle) (ht : (2:K) = 0) (h : Naji.Eqns E f 1) :
    ∃ w, Naji.Word E w := by
  obtain ⟨φ,hφ⟩ := field_projection ht
  apply hc (f := fun i j => φ (f i j)) hg
  constructor
  · intro i j e; rw [←map_sub,h.edge e,hφ]
  · intro i j k e a b; rw [h.line e a b]
  intro i j k hn a b c
  rw [←map_sub,←map_add,←map_sub,h.angle hn a b c,hφ]

theorem field_solution {V : Type} {E : V → V → Prop} {f : V → V → ZMod 2}
    (ht : (2:K) = 0) (h : Naji.Eqns E f 1) :
    Naji.Eqns E (fun i j => digit K (f i j)) 1 := by
  constructor
  · intro i j e; rw [←digit_sub ht,h.edge e,digit_one]
  · intro i j k e a b; rw [h.line e a b]
  intro i j k hn a b c
  rw [←digit_sub ht,←digit_add ht,←digit_sub ht,h.angle hn a b c,digit_one]

end Rank2.Prime
