import GMP.Refresh.Route

/-!
# A symmetric contact matrix from a named basis
-/

namespace GMP.Refresh

open GMP.Graphic Matrix Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {K L : Mat V V} {U : Finset V}

open Module

variable {W I : Type} [AddCommGroup W] [Module Bit W] [Fintype I]
   {C : V → W} {e : I → V} {b : Basis I Bit W} {onSide : V → Bool}

noncomputable def direct (C : V → W) (onSide : V → Bool) (e : I → V)
    (b : Basis I Bit W) (x y : V) : Bit :=
  if onSide y then 0 else ∑ i, if x = e i then b.coord i (C y) else 0

noncomputable def kernel (C : V → W) (onSide : V → Bool) (e : I → V)
    (b : Basis I Bit W) : Mat V V :=
  .of fun x y => direct C onSide e b x y + direct C onSide e b y x

omit [Fintype V] in
theorem direct_off (outside : ∀ x, onSide x = true ↔ x ∈ Set.range e)
    {x : V} (off : onSide x = false) (y : V) : direct C onSide e b x y = 0 := by
  have none (i : I) : x ≠ e i :=
    fun ne => Bool.noConfusion (off.symm.trans ((outside x).mpr ⟨i,ne.symm⟩))
  simp [direct,none]

omit [Fintype V] in
theorem direct_named (inj : Function.Injective e)
    (i : I) (y : V) : direct C onSide e b (e i) y =
      if onSide y then 0 else b.coord i (C y) := by
  classical
  simp [direct,inj.eq_iff]

omit [Fintype V] in
theorem framed (inj : Function.Injective e) (basis : ∀ i, C (e i) = b i)
    (outside : ∀ x, onSide x = true ↔ x ∈ Set.range e) :
    Frame (kernel C onSide e b) C onSide e b where
  inj := inj
  selected := outside
  basis := basis
  sym _ _ := add_comm _ _
  zero := by
    intro x y same
    rw [kernel,of_apply]
    cases hx : onSide x with
    | false => rw [direct_off outside hx,direct_off outside (same.symm.trans hx),add_zero]
    | true => simp [direct,hx,same.symm.trans hx]
  row := by
    intro i x off
    rw [kernel,of_apply,direct_off outside off,direct_named inj,add_zero,ite_eq_right
      (show onSide x ≠ true by simp [off])]

end GMP.Refresh
