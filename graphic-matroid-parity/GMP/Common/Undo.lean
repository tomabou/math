import GMP.Common.Basis

/-!
# Expansion in the new symbols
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

noncomputable def undo (x : Node n m) : SignalSpace n m :=
  if p : atom x = h.unitBasis x then atom x
  else atom x + atom ((h.basis_ok.split x).resolve_left p).choose

theorem undo_near (nz : h.undo x y ≠ 0) : h.Together x y := by
  by_cases eq : x = y
  · subst y
    exact h.together_self x
  rw [undo] at nz
  split at nz
  · exact (nz (ite_eq_right eq)).elim
  next p =>
    have ⟨common,_⟩ := ((h.basis_ok.split x).resolve_left p).choose_spec
    rw [Pi.add_apply,atom,ite_eq_right eq,zero_add] at nz
    have same := of_not_not fun ne => nz (ite_eq_right ne)
    exact same ▸ common

theorem atom_sum_of {W : Type} [AddCommMonoid W] [Module Bit W] (x : Node n m)
    (g : Node n m → W) : ∑ y, atom x y • g y = g x := by
  rw [sum_eq_single x]
  · simp [atom]
  · intro y _ ne
    rw [atom,ite_eq_right ne.symm,zero_smul]
  simp

theorem undo_value (x : Node n m) :
    ∑ y, h.undo x y • h.unitBasis y = atom x := by
  rw [undo]
  split
  · next p => exact (atom_sum_of x _).trans p.symm
  next p =>
    simp only [Pi.add_apply,add_smul,sum_add_distrib,atom_sum_of]
    exact ((h.basis_ok.split x).resolve_left p).choose_spec.2.symm

theorem undo_pairing (f : SignalSpace n m →ₗ[Bit] Bit) (x : Node n m) :
    ∑ y, h.undo x y * f (h.unitBasis y) = f (atom x) := by
  have e := congrArg f (h.undo_value x)
  simpa only [map_sum,map_smul,smul_eq_mul] using e

end GMP.Panels.FrozenChart
