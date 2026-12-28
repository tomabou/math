import GMP.Panels.HarmonicUndo

namespace GMP.Panels.Harmonic

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen


variable [Fintype V]

def face (t : State V Bit) (C : V → Bit) (x : V) :=
  ∑ y, Pf.contact t x y * C y

def extend (t : State V Bit) (d : Step2 V) (C : V → Bit) (x : V) :=
  C x + atom d.bud x * face t C d.tip + atom d.tip x * face t C d.bud

theorem outside (prior : d.old x) :
    extend t d C x = C x := by simp [extend,atom,Ne.symm prior.1,Ne.symm prior.2]

theorem updated (t : State V Bit) (d : Step2 V) (C : V → Bit) (x : V) :
    face t (extend t d C) x =
      face t C x + Pf.contact t x d.bud * face t C d.tip +
        Pf.contact t x d.tip * face t C d.bud := by
  change ∑ y, Pf.contact t x y * extend t d C y = _
  simp only [extend,mul_add,sum_add_distrib,atom,ite_mul,zero_mul,one_mul,mul_ite,mul_zero,
    sum_ite_eq,mem_univ,↓reduceIte]
  rfl

omit [DecidableEq V] in
theorem symmetric (t : State V Bit) (C E : V → Bit) :
    ∑ x, C x * face t E x = ∑ y, E y * face t C y := by
  simp only [face,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have e : Pf.contact t x y = Pf.contact t y x := Pf.bit_symmetric ..
  rw [e]
  ac_rfl

end GMP.Panels.Harmonic

