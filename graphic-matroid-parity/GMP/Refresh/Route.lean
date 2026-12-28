import GMP.Refresh.Frame

namespace GMP.Refresh

open GMP.Graphic Matrix Finset

variable {V : Type} [DecidableEq V] [Fintype V]
  {K L : Mat V V} {U : Finset V}

open Module

variable {W I : Type} [AddCommGroup W] [Module Bit W] [Fintype I]
   {C : V → W} {e : I → V} {b : Basis I Bit W} {onSide : V → Bool}

namespace Frame

variable (h : Frame K C onSide e b)

include h

omit [DecidableEq V] in
theorem evaluate (f : W →ₗ[Bit] Bit) (a : Vec V)
    (values : ∀ i, f (C (e i)) = a (e i)) {x : V} (off : onSide x = false) :
    f (C x) = (K *ᵥ a) x := by
  conv => lhs; rw [← b.sum_repr (C x),map_sum]
  apply Fintype.sum_of_injective e h.inj
  · intro y hy
    have no : onSide y = false := Bool.eq_false_iff.mpr (mt (h.selected y).mp hy)
    change K x y * a y = 0
    rw [h.zero (off.trans no.symm),zero_mul]
  intro i
  rw [map_smul,smul_eq_mul]
  change b.repr (C x) i * f (b i) = K x (e i) * a (e i)
  rw [h.sym,h.row i x off,← h.basis,values,Basis.coord_apply]

omit [DecidableEq V] in
theorem cutting (a d : Vec V) :
    Cut C (join onSide a d) ↔ ∀ x, onSide x = false → d x = (K *ᵥ a) x := by
  constructor
  · rintro ⟨f,k⟩ x off
    rw [← h.evaluate f a _ off,k,join,off,ite_eq_right Bool.false_ne_true]
    intro i
    rw [k,join,ite_eq_left (h.on _)]
  intro eq
  let f := b.constr Bit (a ∘ e)
  have at_e (i : I) : f (C (e i)) = a (e i) := by
    rw [h.basis,Basis.constr_basis]
    rfl
  refine ⟨f,fun x => ?_⟩
  unfold join
  cases t : onSide x
  · exact (h.evaluate f a at_e t).trans (eq x t).symm
  obtain ⟨i,rfl⟩ := (h.selected _).mp t
  exact at_e i

theorem route (a d : Vec V) : Route C onSide a d ↔ d = K *ᵥ a := by
  rw [Route,h.flowing,h.cutting]
  constructor
  · rintro ⟨u,v⟩
    funext x
    cases hx : onSide x
    · exact v x hx
    exact u x hx
  rintro rfl
  exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem swaps {J : Type} [Fintype J] {p : J → V} {b' : Basis J Bit W}
    {fresh : V → Bool} (k : Frame L C fresh p b')
    (change : ∀ x, x ∈ U ↔ onSide x ≠ fresh x) : Swaps K L U := by
  have eq (a d : Vec V) :
      join fresh (mix U a d) (mix U d a) = join onSide a d := by
    funext x
    simp only [join,mix,change]
    cases fresh x <;> cases onSide x <;> rfl
  intro a
  symm
  rw [← k.route,Route,eq,eq]
  exact (h.route _ _).mpr rfl

end Frame
end GMP.Refresh
