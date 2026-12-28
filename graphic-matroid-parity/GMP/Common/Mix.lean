import GMP.Common.Undo

/-!
# Keeping a common entry and the private link

The empty option restores an affine combination of total weight one.
The old mass suppresses sealed coordinates before applying the inverse
change of generators. An inverse can itself meet a sealed slot.
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

noncomputable def newSymbol : Option (Node n m) → SignalSpace n m
  | none => 0
  | some x => h.unitBasis x

noncomputable def rewritten (C : SignalSpace n m) (z : Node n m) :=
  ∑ x, h.clear C x * h.undo x z

noncomputable def newMass (C : SignalSpace n m) : Option (Node n m) → Bit
  | none => 1 - ∑ x, h.rewritten C x
  | some x => h.rewritten C x

theorem normalized_new (C : SignalSpace n m) : ∑ q, h.newMass C q = 1 := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

theorem named_new (nz : h.newMass C (some y) ≠ 0) :
    ∃ x, h.mass C (some x) ≠ 0 ∧ h.Together x y := by
  obtain ⟨x,_,v⟩ := exists_ne_zero_of_sum_ne_zero
    (show ∑ x, h.clear C x * h.undo x y ≠ 0 from nz)
  exact ⟨x,left_ne_zero_of_mul v,h.undo_near (right_ne_zero_of_mul v)⟩

theorem rewritten_eq (f : SignalSpace n m →ₗ[Bit] Bit)
    (sealed : ∀ x, t.Sealed x → f (atom x) = 0)
    (C : SignalSpace n m) :
    f C = ∑ q, h.newMass C q * f (h.newSymbol q) := by
  rw [h.clear_eq f sealed C,Fintype.sum_option,Fintype.sum_option]
  simp only [symbol,newSymbol,map_zero,mul_zero,zero_add,mass,newMass,rewritten,
    sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum,h.undo_pairing]

theorem mix_new {A : h.Plate} (a : h.Reduced A) (c : h.Terminal) (g : h.Group) (j : ℕ)
    (C : SignalSpace n m) :
    A c (h.outlet g j C) = ∑ q, h.newMass C q * A c (h.outlet g j (h.newSymbol q)) := by
  obtain ⟨f,e,off⟩ := a.line c g j
  rw [e C,h.rewritten_eq f off C]
  simp only [e (h.newSymbol _),mul_add,sum_add_distrib,← sum_mul,h.normalized_new,one_mul]

end GMP.Panels.FrozenChart
