import WLMI.SetupHeight.GateAtoms

/-! # Actual multiplication and inversion in the sampled field -/
noncomputable section
namespace WLMI.GateBits
open WLMI.History WLMI.BodyHeight WLMI.Model WLMI.Height
open WLMI.Twin (tree)
open WLMI.PivotBits.TraceCheck
open WLMI.TallBits (eqQ matLink build_out)
open WLMI.Uniform WLMI.Uniform.Rational WLMI.Scalar
variable {d k a b t : ℕ} {v : Raw ℚ d} {x : V}

set_option maxHeartbeats 700000
set_option maxRecDepth 4096

abbrev vector (d : ℕ) := Twin.vec (Fin d) eqQ
abbrev raw (v : Raw ℚ d) := (vector d).repr (K:=ℚ) v
abbrev matrix (M : Gauss.Sq ℚ d) := (matLink d d).repr (K:=ℚ) M

def Bounded (d k : ℕ) (x : V) :=
  ∃ v : Raw ℚ d, x = raw v ∧ PivotBits.Joint rational (Components v) k

theorem raw_small (hv : PivotBits.Joint rational (Components v) k) :
    Entries k (raw v) := by
  intro i
  have he : raw v = .array (fun i => .field (v i)) :=
    congrArg Twin.Value.array (funext fun i => Twin.includeScalar_self (v i))
  rw [he,Twin.Value.read]
  split
  · exact magnitude_le.mpr (hv.reduced ⟨_,rfl⟩)
  · change magnitude 0 ≤ _
    rw [magnitude_le]
    simp [WeightBits.Height]; exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))

theorem act_value (M : Gauss.Sq ℚ d) (v : Raw ℚ d) :
    out (tree (actCode (K:=ℚ) d).program) (.prod (matrix M) (raw v)) = matrix (act M v) :=
  build_out (actCode d) (Twin.Proofs.WLMI.Uniform.actCode eqQ d) (M,v)

theorem unit_value (M : Gauss.Sq ℚ d) (v : Raw ℚ d) :
    out (tree (unitCode (T:=ℚ) (X:=Gauss.Sq ℚ d × Raw ℚ d) d).program)
      (.prod (matrix M) (raw v)) = raw (unit ℚ d) :=
  build_out (unitCode d) (Twin.Proofs.WLMI.Uniform.unitCode eqQ
    (Twin.pair (matLink d d) (vector d)) d) (M,v)

theorem cells_small {M : Gauss.Sq ℚ d} (h : Table rational M k) : Cells k (matrix M) :=
  encoded (D:=M) h

theorem product (c : Uniform.Ticket d)
    (h : Bounded d b x.fst ∨ Bounded d b x.snd)
    (hk : 3*d+2 ≤ k) (hb : shiftCost d b ≤ k) :
    OK k (tree (timesCode (K:=ℚ) d).program) (.prod (matrix (companion ℚ c)) x) := by
  apply seq
  · apply pair
    · apply seq
      · exact free rfl
      apply action
      simplifyOut
      exact cells_small (GaussBits.raise_table (companion_height c) hk)
    · exact free rfl
  apply leftVec
  simplifyOut
  rcases h with ⟨v,hv,hv'⟩|⟨v,hv,hv'⟩
  · left
    unfold Twin.Value.fst at hv
    erw [hv,act_value]
    exact cells_small (GaussBits.raise_table (matrix_height (companion_height c) hv') hb)
  · right
    unfold Twin.Value.snd at hv
    rw [hv]
    exact raw_small (hv'.mono (by unfold shiftCost at hb; omega))

abbrev engine (Q : MM.Square) (hd : 0 < d) :=
  Gauss.fast (K:=ℚ) (a:=2) (d:=1) Q (by decide) hd le_rfl le_rfl

theorem reciprocal (Q : MM.Square) (hd : 0 < d) (c : Uniform.Ticket d)
    (h : Bounded d b x) (hk : 3*d+2 ≤ k) (hb : shiftCost d b ≤ k)
    (hp : GaussBits.price (a:=2) (d:=1) Q d (shiftCost d b) ≤ k) :
    OK k (tree (invertCode (engine Q hd)).program) (.prod (matrix (companion ℚ c)) x) := by
  obtain ⟨v,rfl,hv⟩ := h
  apply seq
  · apply pair
    · apply seq
      · exact action d (cells_small (GaussBits.raise_table (companion_height c) hk))
      erw [act_value]
      have ht := matrix_height (companion_height c) hv
      exact inverse _ (cells_small (GaussBits.raise_table ht hb))
        ((GaussBits.fast (a:=2) (d:=1) Q (by decide) hd le_rfl le_rfl (X:=act _ _) ht).mono hp)
    · exact free rfl
  apply leftVec
  right
  erw [out_pair]
  change Entries _ (out _ _)
  erw [unit_value]
  exact raw_small ((unit_height _).mono (Nat.zero_le _))

end WLMI.GateBits
end
