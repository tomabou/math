import UFacEntry
import UElim

/-! # Constructing the rank-two factors once

For each coefficient M, compute a padded inverse G, select the pivot
columns of M and the corresponding rows of G M, and supply zero wires
for unused channels. The input and each of the two factors are stored
as tables of addresses, so the stacked views never replay elimination.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

variable {I J K F : Type} [Ix I] [Ix J] [Ix K] [DecidableEq J] [DecidableEq K]

namespace Job

def singleFactor (A : Matrix J K Slot) : Job (Coeff.Pair J K) := do
  let a ← matrix fun i j => pure (A i j)
  let e ← elim a
  let H ← mm e.inv a
  let p := Coeff.pick e.g a H
  let U ← matrix fun i j => pure (p.left i j)
  let V ← matrix fun i j => pure (p.right i j)
  return ⟨U,V⟩

def factor (B : I → Matrix J K Slot) : Job (UpdateSlots I J K) := do
  let pairs ← tab (fun i => singleFactor (B i))
  return Coeff.stack pairs

end Job

namespace Checks
variable [Field F] [Height F] [DecidableEq F] [Fintype I] [Fintype J] [Fintype K]
    {s : Tape F} {N L : ℕ} {A : Matrix J K Slot} {B : I → Matrix J K Slot}
    {M : Matrix J K F} {P : I → Matrix J K F}

omit [DecidableEq J] [DecidableEq K] in
private theorem storeMatrix (a : s.Mat A M L) (H : ℕ) :
    Checks s (Job.matrix fun i j => pure (A i j)) (card J * card K * 12 + 2) H
      (fun t z => t.Mat z M L) :=
  mat (c := 0) (fun i j _ st => .done ((a i j).use st))

theorem singleFactor (a : s.Mat A M L) (r : M.rank ≤ 2)
    (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.singleFactor A) (Coeff.singleFee N) (hFactor N L)
      (fun t ans => Coeff.Represents t ans M (hFactor N L)) := by
  unfold Job.singleFactor
  refine (storeMatrix a _).bind' (Coeff.single_cost hJ hK) le_rfl ?_
  intro q _ A' ha
  refine (elim ha hJ hK).bind' le_rfl (Factor.elim_height N L) ?_
  rintro t qt e ⟨G,hG,v,piv,rnk⟩
  refine (mm hG (ha.use qt)).bind' le_rfl (Factor.factor_height hJ) ?_
  intro u tu H hH
  have := Factor.input_height N L
  obtain ⟨U,V,hU,hV,hprod⟩ := Coeff.picked ((ha.use (qt.trans tu)).mono (by omega))
    (hH.mono (Factor.factor_height hJ)) (by omega) v piv (rnk.symm.trans_le r)
  refine (storeMatrix hU _).bind' le_rfl le_rfl ?_
  intro z uz l hl
  refine (storeMatrix (hV.use uz) _).bind' (d := 0) le_rfl le_rfl ?_
  intro y zy r hr
  exact .done ⟨U,V,hl.use zy,hr,hprod⟩

theorem factor [DecidableEq I] (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2) (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.factor B) (factorFee N) (hFactor N L) (fun t w =>
      ∃ u, t.Upd w u (hFactor N L) ∧ Factors u (fun i => Matrix.toLin' (P i))) := by
  unfold Job.factor
  have pairs := tab (s := s) (f := fun i => Job.singleFactor (B i))
    (P := fun i t ans => Coeff.Represents t ans (P i) (hFactor N L))
    (fun _ _ _ h _ q => q.use h) (fun i _ st => singleFactor ((b i).use st) (r i) hJ hK)
  refine pairs.bind' (d := 0) (Coeff.factor_cost hI) le_rfl ?_
  exact fun _ _ _ h => .done (Coeff.stacked h)

end Checks
end SymbolicRank.Uniform
