import FastLDMI.Global.Finder.Issued
import FastLDMI.Global.Finder.Saturated

/-! # A contributing coordinate in the persistent basis -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V G K : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Field K]
    {k i j : V} {s : Slots V} {B : Matrix V V K} {f x y : V → K}
    {u : Record V K} {m : Heavy.Machine V K} {D : Finset V} {q : V → ℤ} {a : ℤ}
    {g : V → G} {h : Heads g} {R : Table.Tables g K} {w : Shelf h K}
    {T : Table V K} {W : Finset V → Prop} {A : Arms.Allowed g} {l : ℤ}
    {p : Arms.Point k K}


def Nominee (u : Record V K) (p : Arms.Point k K) (i : V) :=
  ∃ x, p.reads x ∧ x ⬝ᵥ u.vector i ≠ 0 ∧ ∀ j, j ≠ i → x ⬝ᵥ u.vector j = 0

def Hit (u : Record V K) (k : V) (S : Table V K) (W : Finset V → Prop)
    (D : Finset V) (i : V) :=
  ∃ p, proposal k S W D p ∧ Nominee u p i

/-- Every scalar test which detects the actual response detects one old
basis member whose coefficient in that response is nonzero. -/
theorem nominate (t : Board k u) (full : u.indices = univ) (d : p.reads x) :
    ∃ i, Nominee u p i ∧ x ⬝ᵥ u.vector i ≠ 0 := by
  have surj : Function.Surjective u.vector.mulVec := by
    intro y
    obtain ⟨r,m⟩ := t.free y
    exact ⟨r,funext fun i => m i (by rw [full];exact mem_univ _)⟩
  have inj := Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp surj)
  choose y hy using surj
  let v (i : V) := y (Star.unitVec K i)
  have eq (i j : V) : v i ⬝ᵥ u.vector j = if i = j then 1 else 0 :=
    (dotProduct_comm ..).trans ((congrFun (hy _) j).trans (Star.delta ..))
  have x' : x = ∑ i : V, (x ⬝ᵥ u.vector i) • v i := by
    apply inj
    ext j
    simp only [mulVec,dotProduct_comm _ x,dotProduct_sum,dotProduct_smul,
      dotProduct_comm (u.vector j) (v _),eq,smul_eq_mul,mul_ite,mul_zero,mul_one,sum_ite_eq',mem_univ,
      ite_true]
  change x ⬝ᵥ p.vec ≠ 0 at d
  rw [x',sum_dotProduct] at d
  obtain ⟨i,_,a⟩ := exists_ne_zero_of_sum_ne_zero d
  rw [smul_dotProduct,smul_eq_mul] at a
  obtain ⟨r,w⟩ := mul_ne_zero_iff.mp a
  exact ⟨i,⟨v i,w,by rw [eq,if_pos rfl];exact one_ne_zero,
    fun j n => by rw [eq,if_neg n.symm]⟩,r⟩

end
end FastLDMI.Global.Signal
