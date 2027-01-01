import FastLDMI.Tier.Scatter

/-! # The map of a simultaneous motion in a partially sealed forest -/


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

namespace Pending
variable (p : Pending P Y x M θ)
include p

theorem split : reload x = (undo x).transformed x.B + internal x := by
  ext i j
  rw [reload,internal,of_apply,add_apply,of_apply]
  split
  · rename_i m
    have w (a b) (e : x.m a = x.m b) : x.B a b = 0 := by
      by_contra t
      exact p.border a b t e
    rw [Motion.Code.sparse]
    simp only [show (undo x).group = x.m from rfl,w i j m,w i (x.m j) (m.trans (p.fixed j).symm),
      w (x.m i) j ((p.fixed i).trans m),w (x.m i) (x.m j) (by rw [p.fixed,p.fixed,m])]
    cases below x i <;> simp
  rw [add_zero]

theorem contact : slide (reload x) * recovered x M =
    basis (undo x).forward * (slide x.B * M) := by
  rw [recovered,p.split,← Matrix.mul_assoc,← Matrix.mul_assoc,slide_mul,add_neg_cancel_right,
    ← Matrix.mul_assoc (basis _),basis_slide p.undo_ok.unit,p.undo_ok.inv]
  rfl

end Pending

def moved (mate : V → V) (x : Store V K) (M : Polar.Change V K) (d : Decision V K) (u : ℤ) :=
  recovered (stage mate x d u) (stageMap x d M)

def combined (mate : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) :=
  (undo (stage mate x d u)).forward * d.forward

theorem Represents.relabel {B L : Matrix V V K} {J : Finset V}
    (h : Represents M B J) (u : IsUnit L.det) :
    Represents (basis L * M) B J := by
  have e : Horizontal (basis L) := by
    intro x w
    rw [basis_mv,w,mulVec_zero]
    rfl
  have v := h.change (basis_iso u) ((basis_iso u).mul h.1) e
    (s := ∅) (by rw [turn_empty,Matrix.mul_one])
  rw [show symmDiff (∅ : Finset V) J = J by ext; simp [mem_symmDiff]] at v
  exact v


namespace Move
variable (z : Move P Y x M d u θ)
include z

theorem total :
    slide (advance P.mate x d u).B * moved P.mate x M d u =
      basis (combined P.mate x d u) * (slide x.B * M) := by
  rw [moved,advance,show (release (stage P.mate x d u)).B = reload (stage P.mate x d u) from rfl,
    z.pending.contact,show (stage P.mate x d u).B = d.outer x.B from rfl,
    z.contact,← Matrix.mul_assoc,basis_mul,combined]

theorem unit : IsUnit (combined P.mate x d u).det := by
  rw [combined,det_mul]
  exact z.pending.undo_ok.unit.mul z.consistent.unit

theorem orient {B : Matrix V V K} {J : Finset V} (a : Represents (slide x.B * M) B J) :
    Represents (slide (advance P.mate x d u).B * moved P.mate x M d u) B J := by
  rw [z.total]
  exact a.relabel z.unit

theorem advance :
    Cache P Y All (Arbor.advance P.mate x d u) (moved P.mate x M d u) ∧
      Clear Y All (Arbor.advance P.mate x d u) (θ-u) :=
  z.pending.finish

end Move

end
end FastLDMI.Tier
