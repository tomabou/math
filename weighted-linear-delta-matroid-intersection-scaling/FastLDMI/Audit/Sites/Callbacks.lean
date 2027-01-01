import FastLDMI.Audit.Sites.Warm
import FastLDMI.Audit.Sites.Evaluate
import FastLDMI.Audit.Sites.KeyPanel

/-!
Assemble both families of callbacks with the charged list procedures.
Equality is for the closure itself, hence for all later queries,
including the operation counts and every recovery derivation.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Lane
noncomputable section

def response (U : List (TF.Entry V K)) (J : List (Dag.Label (Fin n) K)) (r : V → K) :
    Measured (List K) :=
  let a := fillRows n U r
  let b := evaluate a.result J
  ⟨b.result,a.time+b.time+steps [.read,.jump,.read,.jump,.read,.write]⟩

variable [DecidableEq K]

def packedEngine (U : List (TF.Entry V K)) (O : Order (Fin n))
    (C : Board (Fin n) K) (J : List (Dag.Label (Fin n) K)) : TF.Engine V K :=
  ⟨J.length,response U J,Lookup U O C J⟩

omit [DecidableEq V] in
theorem packedEngine_exact (U : List (TF.Entry V K)) (O : Order (Fin n))
    (C : Board (Fin n) K) (J : List (Dag.Label (Fin n) K)) :
    packedEngine U O C J = TF.joined U O C J := by
  have h : Lookup U O C J = TF.Retrieve U O C J := by
    funext i q m
    exact propext lookup_iff
  have v : response U J = TF.applyAll U J := by
    funext r
    simp only [response,TF.applyAll,fill_exact]
  rw [packedEngine,h,v]
  rfl

variable [Fintype V] {D : Finset V} {u : V → V} {M : Mask V} {bit : V → Bool}
    {x : V} {xs l : List V} {y : Many.Extended.Reply V K}

inductive BakeLoop (xs : List V) (M : Mask V) (bit : V → Bool) (u : V → V)
    (x : V) (l : List V) (p : Measured (PanelData V K (x::l) n))
    (old : Addr (x::l) n → Stamp (TJ.Queue.Start (x::l)) (Fin n) K) :
    Many.Extended.Reply V K → ℕ → Prop
  | run {W mask q} :
      Warm (x::l) n p.result.source p.result.tab.sources
        p.result.tab.transit (BuildMany.pin x l) p.result.tab.tags p.result.tab.allowed old W mask q →
      BakeLoop xs M bit u x l p old
        ⟨⟨W.length,maskCall M bit u xs (Coat.skip mask) (callWide p.result.entries W),
          LookupMany (BuildMany.axisOf (x::l)) (BuildMany.order (x::l) n) p.result.source
            p.result.tab.sources p.result.tab.transit W p.result.entries⟩,mask⟩
        (p.time+q+BuildMany.installFee)

theorem bakeLoop_iff {p : Measured (PanelData V K (x::l) n)}
    (old : Addr (x::l) n → Stamp (TJ.Queue.Start (x::l)) (Fin n) K) :
    BakeLoop xs M bit u x l p old y m ↔ BakeKeys xs M bit u x l p y m := by
  have h (W : List (Dag.Label (Addr (x::l) n) K)) :
      LookupMany (BuildMany.axisOf (x::l)) (BuildMany.order (x::l) n) p.result.source
        p.result.tab.sources p.result.tab.transit W p.result.entries =
      FetchRows (BuildMany.axisOf (x::l)) (BuildMany.order (x::l) n) p.result.source
        p.result.tab.sources p.result.tab.transit W p.result.entries := by
    funext i q m
    exact propext lookupMany_iff
  constructor
  · intro z
    cases z with
    | run e =>
      rw [callWide_exact,h]
      exact .run ((warm_iff _).mp e)
  intro z
  cases z with
  | run e =>
    rw [← callWide_exact,← h]
    exact .run ((warm_iff _).mpr e)

end
end FastLDMI.Audit.Sites
