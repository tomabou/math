import FastLDMI.Audit.Sites.KeyWeave
import FastLDMI.Audit.Sites.Bake

/-!
The multiple-source input panel uses exactly the same dictionary
operations as `WeaveKeys`. The dummy site for computing the transit
matrix requires only a pivot and a zero column. Recovery still uses
the array built in the paid source loop.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section
variable {N : List (Channel V K)} {M : Mask V} {D : Finset V} {bit : V → Bool}
    {u : V → V} {x : V} {xs l : List V} {C : V → V → K}

def panelKeys (B : Matrix V V K) (M : Mask V) (bit : V → Bool) (u : V → V)
    (x : V) (l : List V) (C : V → V → K) (N : List (Channel V K)) (n : ℕ) :
    Measured (PanelData V K (x::l) n) :=
  let t := stageKeys N
  let p := setupRows n B ⟨∅,x,0⟩ t.result.1
  let a := maskBits M bit u N n
  let b := zeros K n
  let z := gatherRows n t.result.1 C (x::l)
  let src := fun i => (z.result.2 i).getD b.result
  ⟨⟨t.result.1,fun i => z.result.1 (OrderDual.ofDual i),
     ⟨fun j => (src j,p.result.1.2),p.result.1.2,p.result.2,a.result⟩⟩,
    t.time+p.time+a.time+z.time+b.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]⟩

theorem panelKeys_exact (e : Channels N) (a : M.Shows s) (b : ∀ i, bit i = true ↔ i ∈ D)
    (B : Matrix V V K) (u : V → V) (x : V) (l : List V) (C : V → V → K) (n : ℕ) :
    panelKeys B M bit u x l C N n = panelRows B s D u x l C (bundles N) n := by
  have q (U : List (TF.Entry V K)) : owner n B ⟨∅,x,0⟩ U = owner n B ⟨s,x,0⟩ U := by
    funext i
    rfl
  simp only [panelKeys,panelRows,stageKeys_exact,maskBits_exact _ _ a b e,setupRows,q]

variable [Fintype V] [DecidableEq K] {y : Many.Extended.Reply V K}

inductive BakeKeys (xs : List V) (M : Mask V) (bit : V → Bool) (u : V → V)
    (x : V) (l : List V) (p : Measured (PanelData V K (x::l) n)) :
    Many.Extended.Reply V K → ℕ → Prop
  | run {W mask q} :
      TJ.Queue.Generate (BuildMany.order (x::l) n) p.result.source p.result.tab.sources
        p.result.tab.transit (BuildMany.pin x l) p.result.tab.tags p.result.tab.allowed W mask q →
      BakeKeys xs M bit u x l p
        ⟨⟨W.length,maskCall M bit u xs (Coat.skip mask) (queryRows p.result.entries W),
          FetchRows (BuildMany.axisOf (x::l)) (BuildMany.order (x::l) n) p.result.source
            p.result.tab.sources p.result.tab.transit W p.result.entries⟩,mask⟩
        (p.time+q+BuildMany.installFee)

theorem bakeKeys_iff (a : M.Shows xs.toFinset) (b : ∀ i, bit i = true ↔ i ∈ D)
    (p : Measured (PanelData V K (x::l) n)) :
    BakeKeys xs M bit u x l p y m ↔ BakeRows xs D u x l p y m := by
  have t := mask_test a b (fun i => (List.mem_toFinset (a:=i) (l:=xs)).mpr) u
  constructor
  · intro q
    cases q with
    | run e =>
      rw [maskCall_exact t]
      exact .run e
  intro q
  cases q with
  | run e =>
    rw [answerRows,← maskCall_exact t]
    exact .run e

end
end FastLDMI.Audit.Sites
