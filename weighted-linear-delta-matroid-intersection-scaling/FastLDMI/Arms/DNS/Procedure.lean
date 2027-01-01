import FastLDMI.Arms.DNS.Reindex
import FastLDMI.Arms.Coordinates.Unique
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Executable split and survey recursion

`Fresh` creates one index. `Chain` descends through the larger children
using that index and invokes `Fresh` only on the unprocessed residue of
the smaller child. All work sets are stored as duplicate-free sublists
in physical order, with cached lengths. `toFinset` is their denotation.
The equality premises identify the actual lists returned by earlier
steps, and are not runtime comparisons.

A one-pair leaf stores the selected pivot, the zone list reference,
and the coordinate-unit normal, whose entries are initialized by a
single loop over the local addresses.
-/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}
variable [Fintype V] [DecidableEq K]
    {P Q L R : List (Site V K)} {m' : ℕ} {c : Measured (Fork V K)}


def finishList (P L R : List (Site V K)) :=
  let a := paste R L
  let b := paste a.result P
  (⟨b.result,a.time+b.time+steps [.read,.jump,.read,.jump,.write]⟩ :
    Measured (List (Site V K)))

omit [Fintype V] [DecidableEq K] [DecidableEq V] [Field K] in
theorem finishList_result (P L R : List (Site V K)) :
    (finishList P L R).result = P ++ L ++ R := by
  simp [finishList,paste_result]

omit [Fintype V] [DecidableEq K] [DecidableEq V] [Field K] in
theorem finishList_time (P L R : List (Site V K)) :
    (finishList P L R).time = 13+10*L.length+10*P.length := by
  simp only [finishList,paste_time,steps,List.length_cons,List.length_nil]
  omega

def startFee := steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.read,
  .jump,.read,.read,.read,.jump,.read,.write,.write,.write]

def leafFee (n : ℕ) := steps [.read,.read,.jump,.read,.read,.jump,.read,.write,
  .write,.write,.write,.write] + n*steps [.read,.jump,.read,.read,.jump,.write,.add,.write]

def recurseFee := steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,
  .read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,
  .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.write,.write]

def emptyFee := steps [.read,.jump,.write]

mutual
inductive Fresh (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    Finset V → List (Site V K) → ℕ → Prop
  | empty : Fresh d h B k ∅ [] emptyFee
  | init {s v l P m} : order d s = v :: l →
      Chain d h B k (v :: l) (partners h (v :: l)).result v s
        (Seg.prepare B (v :: l) v k (v :: l)).result P m →
      Fresh d h B k s P
        (startFee+(partners h (v :: l)).time+(Seg.prepare B (v :: l) v k (v :: l)).time+m)

inductive Chain (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) :
    List V → (V → V) → V → Finset V → Seg V → List (Site V K) → ℕ → Prop
  | leaf {xs mate v s T} : s.card ≤ 2 →
      Chain d h B k xs mate v s T [singletonSite K s ((order d s).headD v)] (leafFee s.card)
  | split {xs mate v s T} {c : Measured (Fork V K)} {P u L R j b m} :
      2 < s.card → c = cut B mate xs k v (order d s) T →
      Pour d h B c.result.left.toFinset c.result.column P u j →
      Fresh d h B k u L b →
      Chain d h B k xs mate v c.result.right.toFinset c.result.root R m →
      Chain d h B k xs mate v s T (finishList P L R).result
        (recurseFee+c.time+j+b+m+(finishList P L R).time)
end

end FastLDMI.Arms.DNS
