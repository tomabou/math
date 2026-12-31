import Rank2.Large.Pair
import Rank2.OnlineBatch.Certified
import Rank2.OnlineBatch.DyeTable
import Rank2.OnlineBatch.Issue
import Rank2.Large.Colour

/-! Access the two requested cut masks through the profile dictionary,
compare their sizes and isolate the three residual sets. -/
set_option autoImplicit false
namespace Rank2.Online.Batch.Dye
open Large Paint Listing
variable {I E : Type}
    [Fintype I] [Address I] [Listing I] [DecidableEq I]
    [Fintype E] [Address E] [Listing E] [DecidableEq E] [Numbered E]
    {n s c k : ℕ} {W : Wire}

open Assemble
variable {b a : ℕ}

@[noinline, nospecialize] def pairTest (d : Ledger b E) (q : ℕ) (i : Fin (q^2))
    (hc : 2*limit b+3*fee E+13 ≤ c := by decide) :
    EC (Assemble.pairTest (W:=W) (profile d) q i) c 0 := by
  rw [Assemble.pairTest]
  refine EC.le (a:=limit b+(limit b+(3*fee E+9)+1)+1) (b:=0) ?_
    (EC.number (2*q^398 + (3*q^2+1)*(2*q^288)) (by omega)) (by omega)
  let n := q^2+2*i.val
  let u := q^2+2*(i.val+1)
  change EC (PutMask.differenceSize (lookup d n).2 (lookup d u).2) _ _
  refine EC.fetch (fun _ => find d n) (find_value d n) (find_work d n) (find_peak d n) ?_
  intro X hX
  refine EC.fetch (fun _ => find d u) (find_value d u) (find_work d u) (find_peak d u) ?_
  intro Y hY
  rw [← hX,← hY]
  exact EC.differenceSize X.2 Y.2 (by omega)

def position {q : ℕ} (r : Option (Fin (q^2))) := r.elim 0 (fun j => j.val)

theorem position_le {q : ℕ} (r : Option (Fin (q^2))) : position r ≤ q^2 := by
  rcases r with _|x
  · exact Nat.zero_le _
  exact x.isLt.le

@[noinline, nospecialize] def selectPair (d : Ledger b E) (q : ℕ)
    (hc : 2*limit b+3*fee E+17 ≤ c := by decide) :
    EF' (Assemble.selectPair (W:=W) (profile d) q) (position (q:=q)) c 4 := by
  have h : fee (Fin (q^2))=1 := rfl
  let t := EF.scanAll (p:=Assemble.pairTest (W:=W) (profile d) q)
    (a:=0) (c:=c) (fun i => pairTest d q i (by omega)) (by omega)
  exact t.map (out:=position (q:=q)) (f:=fun r => r.elim 0 (fun j => j.val))
    id (fun _ => rfl)

@[noinline, nospecialize] def fields (d : Ledger b E) (q i : ℕ) (S : Finset E)
    (hc : fee E+4 ≤ c := by decide) :
    EF' (Assemble.fields (W:=W) (profile d) q i S)
      (fun t : {p : PiecesOf E // p.1=smaller (profile d) q i} => t.val)
      c (2*limit b+9*fee E+53) := by
  let n := q^2+2*i
  let u := q^2+2*(i+1)
  refine EF'.mono (a:=limit b+(limit b+(3*fee E+16+(3*fee E+16+(3*fee E+16+1)+1)+1)+1)+1)
    ?_ le_rfl (by omega)
  refine EF'.fetch (fun _ => find d n) (find_value d n) (find_work d n) (find_peak d n) ?_
  intro X hX
  refine EF'.fetch (fun _ => find d u) (find_value d u) (find_work d u) (find_peak d u) ?_
  intro Y hY
  dsimp only [Assemble.fields,smaller,sampleAt,cutAt,profile,bands]
  rw [←hX,←hY]
  refine EF'.bind (a:=3*fee E+16) (b:=3*fee E+16+(3*fee E+16+1)+1)
    (Online.cut X.2 Y.2 hc) ?_
  intro A
  refine EF'.bind (a:=3*fee E+16) (b:=3*fee E+16+1) (exclude X.2 A.val hc) ?_
  intro T
  exact (exclude S X.2 hc).map (f:=(A.val,T,·))
    (fun Z => ⟨(A.val,T,Z),A.property⟩) (fun _ => rfl)

end Rank2.Online.Batch.Dye
