import GMP.Panels.HarmonicContact
import GMP.Panels.PfContact

namespace GMP.Panels.Harmonic

open GMP.Graphic GMP.Search UMP.HI UMP.HI.Config Finset

variable {V : Type} [DecidableEq V] {c : Config V}
  {s t : State V Bit} {k : ℕ} {d : Step2 V} {b : V} {e : V × V}
  {M : V → V → Bit} {p : V → Physical.Code V} {f : V × V → V} {x y : V}
  {C E : V → Bit}

open scoped Classical

open UMP.HI.Reverse UMP.Frozen


omit [DecidableEq V] in
theorem from_true {base : V → Bool} (bi : Bipartite base M) (hx : base x = true) (y : V) :
    Physical.bit M x y = M x y := by
  rw [undirected bi]
  have z : M y x = 0 := by
    by_contra h
    exact Bool.noConfusion ((bi y x h).2.symm.trans hx)
  rw [z,add_zero]

omit [DecidableEq V] in
theorem from_false {base : V → Bool} (bi : Bipartite base M) (hx : base x = false) (y : V) :
    Physical.bit M x y = M y x := by
  rw [undirected bi]
  have z : M x y = 0 := by
    by_contra h
    exact Bool.noConfusion ((bi x y h).1.symm.trans hx)
  rw [z,zero_add]

variable (ins : Physical.Insertion c s t d b)
include ins

theorem undo (hx : d.old x) (hy : d.old y) :
    Pf.contact s x y = Pf.contact t x y +
      Pf.contact t x d.bud * Pf.contact t d.tip y +
      Pf.contact t x d.tip * Pf.contact t d.bud y := by
  simp only [Pf.contact,Matrix.of_apply]
  rw [Pf.bit_symmetric t x d.bud,Pf.bit_symmetric t x d.tip,ins.matrix]
  rw [undirected ins.ok.bip,unpivot ins.ok hx hy,unpivot ins.ok hy hx,
    undirected ins.ok.preserved]
  have eq := ins.ok.sideB
  have z := ins.ok.sideT
  cases r : d.tipRow <;> simp only [r,Bool.not_false,Bool.not_true] at eq z
  · rw [from_true ins.ok.preserved eq,from_true ins.ok.preserved eq,
      from_false ins.ok.preserved z,from_false ins.ok.preserved z]
    simp only [Step2.pivot,r,Bool.false_eq_true,↓reduceIte]
    ac_rfl
  rw [from_false ins.ok.preserved eq,from_false ins.ok.preserved eq,
    from_true ins.ok.preserved z,from_true ins.ok.preserved z]
  simp only [Step2.pivot,r,↓reduceIte]
  ac_rfl

end GMP.Panels.Harmonic
