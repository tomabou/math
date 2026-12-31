import Rank2.Prime.Specialize
import Rank2.Prime.Path

/-! If either oriented defect is nonzero and the restricted transfer vanishes, the interaction stays zero in every supported formal direction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
    {a' : Left m (Ext K)} {b' : Right m (Ext K)} {C' : Mid m (Ext K)}
    {F' G' : Frames m (Ext K)}

def Locked (W : Cells m K) (i j : Fin m) := defect W i j ≠ 0 ∨ defect W j i ≠ 0

theorem Locked.symm (h : Locked W i j) : Locked W j i := Or.symm h

theorem locked_hit (hf : Framed a b s F G)
    (ha : AM a' a) (hc : AM C' C) (hb : AM b' b) (hl : Local a' C' b' s)
    (hi : s i = true) (hj : s j = true) (hd : Locked (cells F C G) i j) :
    hit a' C' b' i j = 0 := by
  have hu := at_framed hf ha hb hl
  by_contra hn
  rcases hd with h|h
  · exact (at_defect hf ha hc hb hi hj).nonzero h (hu.edge_equal hl hi hj hn)
  · have hk : hit a' C' b' j i ≠ 0 := by
      rw [hu.hit C' hj hi,hu.skew hl hi hj,←hu.hit C' hi hj]
      exact neg_ne_zero.mpr hn
    exact (at_defect hf ha hc hb hj hi).nonzero h (hu.edge_equal hl hj hi hk)

theorem Ray.locked (hr : Ray C (scales x) S) (hf : Framed a b s F G)
    (hv : Vanishes a C b s t) (hx : Supported s x)
    (hi : s i = true) (hj : s j = true) (hd : Locked (cells F C G) i j) :
    Internal.hit (lhs a C S) (mid C S) (rhs b C S) i j = 0 :=
  locked_hit hf (hr.left a).at_zero hr.center.at_zero (hr.right b).at_zero
    (hr.moved hv hx).local_conditions hi hj hd

theorem locked_terms (hf : Framed a b s F G) (hv : Vanishes a C b s t) (hx : Supported s x)
    (hi : s i = true) (hj : s j = true) (hd : Locked (cells F C G) i j) :
    linearTerm a C b i j (scales x) () () = 0 ∧
    squareTerm a C b i j (scales x) (scales x) () () = 0 := by
  obtain ⟨S,hr⟩ := ray C (scales x)
  exact ((hr.hit a b i j).vanishing (hr.locked hf hv hx hi hj hd)).2

theorem locked_pin (hf : Framed a b s F G) (hv : Vanishes a C b s t)
    (hi : s i = true) (hj : s j = true) (hk : s k = true) (hd : Locked (cells F C G) i j) :
    linearTerm a C b i j (pin k) () () = 0 ∧
    squareTerm a C b i j (pin k) (pin k) () () = 0 := by
  rw [pin_eq]
  exact locked_terms hf hv (fun p hp => by
    simp [show p ≠ k from fun e => by subst p; simp [hk] at hp]) hi hj hd

theorem locked_pair (hf : Framed a b s F G) (hv : Vanishes a C b s t)
    (hi : s i = true) (hj : s j = true) (hk : s k = true) (hl : s l = true)
    (hd : Locked (cells F C G) i j) :
    squareTerm a C b i j (pin k) (pin l) () () +
      squareTerm a C b i j (pin l) (pin k) () () = 0 := by
  have hn : squareTerm a C b i j (pin k+pin l) (pin k+pin l) () () = 0 := by
    rw [pin_eq,pin_eq,←scales_add]
    exact (locked_terms hf hv (fun p hp => by
      simp [show p ≠ k from fun e => by subst p; simp [hk] at hp,
        show p ≠ l from fun e => by subst p; simp [hl] at hp]) hi hj hd).2
  have he := (locked_pin hf hv hi hj hk hd).2
  have hu := (locked_pin hf hv hi hj hl hd).2
  simp only [squareTerm,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply] at hn he hu ⊢
  linear_combination hn - he - hu

end Rank2.Prime
