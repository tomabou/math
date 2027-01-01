import FastLDMI.Audit.Sites.RawBake
import FastLDMI.Audit.Sites.KeyPanel

/-!
The dummy zero query used in the initial setup can use the very same
linear pass as the placeholder row in a source panel. Fill one scalar
for each address in the current region. `rawBake_iff` makes all unused
source slots independent of any placeholder.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable {N : List (Channel V K)} {C : V → V → K} {M : Mask V} {bit : V → Bool}
    {x : V} {xs l : List V} {D : Finset V} {u : V → V}

def clearLocal (old : V → K) : List V → Measured (V → K)
  | [] => ⟨old,0⟩
  | i::l =>
    let r := clearLocal old l
    ⟨Function.update r.result i 0,r.time+steps [.read,.jump,.read,.write]⟩

theorem clearLocal_exact (old : V → K) (l : List V) :
    let r := clearLocal old l
    r.time = (zeros K l.length).time ∧ ∀ i ∈ l.toFinset, r.result i = (0 : V → K) i := by
  induction l with
  | nil => simp [clearLocal,zeros]
  | cons j l ih =>
    rw [clearLocal,List.length_cons,zeros]
    refine ⟨congrArg (· + 4) ih.1,?_⟩
    intro i m
    by_cases e : i = j
    · subst i;exact Function.update_self _ _ _
    exact (Function.update_of_ne e _ _).trans (ih.2 i (by simpa [e] using m))

def localPanel (xs : List V) (old : V → Fin xs.length → K) (idle : V → K)
    (B : Matrix V V K) (M : Mask V) (bit : V → Bool) (u : V → V)
    (x : V) (l : List V) (C : V → V → K) (N : List (Channel V K)) :
    Measured (PanelData V K (x::l) xs.length) :=
  let t := stageKeys N
  let b := clearLocal idle xs
  let p := setupRows xs.length B ⟨∅,x,b.result⟩ t.result.1
  let a := maskBits M bit u N xs.length
  let z := rawGather xs.length old t.result.1 C (x::l)
  ⟨⟨t.result.1,fun i => z.result.1 (OrderDual.ofDual i),
     ⟨fun j => (z.result.2 j,p.result.1.2),p.result.1.2,p.result.2,a.result⟩⟩,
    t.time+p.time+a.time+z.time+b.time+steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.write,.write,.write,.write]⟩

theorem localPanel_exact (e : Channels N) (a : M.Shows xs.toFinset) (b : ∀ i, bit i = true ↔ i ∈ D)
    (r : ReadsEach xs.toFinset (Loom.flat (blocks (bundles N))))
    (old : V → Fin xs.length → K) (idle : V → K)
    (B : Matrix V V K) (u : V → V) (x : V) (l : List V) (C : V → V → K) :
    localPanel xs old idle B M bit u x l C N =
      rawPanel xs.length old B xs.toFinset D u x l C (bundles N) := by
  obtain ⟨t,h⟩ := clearLocal_exact idle xs
  have v := r.front h xs.length B x
  have w (U : List (TF.Entry V K)) (f : V → K) :
      setupRows xs.length B ⟨∅,x,f⟩ U = setupRows xs.length B ⟨xs.toFinset,x,f⟩ U := rfl
  simp only [localPanel,rawPanel,stageKeys_exact,stage_exact,t,maskBits_exact _ _ a b e,w,v]

end FastLDMI.Audit.Sites
