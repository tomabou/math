import FastLDMI.Audit.Sites.Counter
import FastLDMI.Audit.Sites.KeyWeave
import FastLDMI.Audit.Sites.Build

/-!
The finite ranges used to traverse a compressed axis are produced
inside the setup charge. `axisAt` emits the addresses used by the
compact scan. `beginAt` and `mountAt` emit the address list retained
by a single-source engine, together with the width and any children.
Its key function is the stored index itself.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TF

def axisAt (n : ℕ) : Measured (List (Fin n)) :=
  let x := countdown n id []
  ⟨x.result,x.time+steps [.read,.write,.write,.jump]⟩

theorem axisAt_exact (n : ℕ) :
    axisAt n = ⟨(localAxis n).indices,scanInit n⟩ := by
  rw [axisAt,singleAddresses_exact]
  apply congrArg₂ Measured.mk rfl
  simp only [steps,scanInit,List.length_cons,List.length_nil]
  omega

def setOrder : (n : ℕ) → List ℕ → Measured (List ℕ)
  | 0,l => ⟨l,steps [.read,.jump]⟩
  | n+1,l =>
    let z := setOrder n (n::l)
    ⟨z.result,z.time+steps [.read,.jump,.add,.read,.write,.write,.read,.jump]⟩

theorem setOrder_exact (n : ℕ) (l : List ℕ) :
    setOrder n l = ⟨(standardOrder n).axis.indices.map Fin.val ++ l,2+n*8⟩ := by
  change setOrder n l = ⟨(List.finRange n).map Fin.val ++ l,2+n*8⟩
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [setOrder,ih,List.finRange_succ_last]
    simp [List.map_map,Function.comp_def,steps,Nat.add_mul,Nat.add_assoc]

def header := steps [
    .read,.jump,.read,.jump,.write,.read,.read,.write,.write,.write,
    .read,.jump,.read,.write,.read,.write]

def beginAt (U : List (Entry V K)) : Measured (ℕ × List ℕ) :=
  let x := countWidth U
  let y := setOrder x.result []
  ⟨(x.result,y.result),x.time+y.time+header⟩

omit [Field K] [DecidableEq V] in
theorem beginAt_exact (U : List (Entry V K)) :
    beginAt U = ⟨(width U,(standardOrder (width U)).axis.indices.map Fin.val),startCost U⟩ := by
  simp only [beginAt,countWidth_exact,setOrder_exact,List.append_nil]
  apply congrArg₂ Measured.mk rfl
  simp only [header,startCost,steps,List.length_cons,List.length_nil]
  omega

def mountAt (N : List (Channel V K)) :=
  let x := prepareKeys N
  let y := setOrder x.result.2 []
  (⟨(x.result,y.result),x.time+y.time+header⟩ :
    Measured ((List (Entry V K) × ℕ) × List ℕ))

omit [Field K] [DecidableEq V] in
theorem mountAt_exact (N : List (Channel V K)) :
    let p := stageKeys N
    mountAt N = ⟨(p.result,(standardOrder p.result.2).axis.indices.map Fin.val),p.time⟩ := by
  simp only [mountAt,setOrder_exact,List.append_nil,stageKeys]
  apply congrArg₂ Measured.mk rfl
  simp only [header,steps,List.length_cons,List.length_nil]
  omega

end FastLDMI.Audit.Sites
