import FastLDMI.Audit.Sites.Access
import FastLDMI.Audit.Sites.Stage

/-!
The parent's packed array contains the response, pivot and child
dictionary. The availability loop uses point operations exclusively.
It computes the predicate for a pivot on demand. Evaluating `strike`
on each child tests both endpoints, with no implicit set operation.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

structure Channel (V K : Type) where
  keys : Sparse.Entries V
  o : Arms.TJ.Extended.Reply V K

def Channel.bundle (X : Channel V K) : Bundle V K := ⟨X.keys.rows,X.o⟩
abbrev bundles (P : List (Channel V K)) := P.map Channel.bundle
def Channels (P : List (Channel V K)) := ∀ x ∈ P, Indexed x.keys

variable {N : List (Channel V K)} {M : Mask V} {D : Finset V}
    {bit : V → Bool} {u : V → V}

def chooseBit (M : Mask V) (bit : V → Bool) (u : V → V) (i : ℕ) :
    ℕ → List (Channel V K) → Measured Bool
  | _,[] => ⟨false,steps [.read,.jump,.write]⟩
  | l,Z::N =>
    let stop := l+(Z.o.api.width+1)
    let part := steps [
      .read,.read,.jump,.read,.write,.read,.read,.add,.jump,.read,
      .read,.jump,.read,.read,.jump,.write,.read,.jump]
    if i < stop then
      if i = l then
        let t := blocked M bit u Z.o.pivot
        ⟨!t.result,part + t.time + steps [.read,.write]⟩
      else
        let a := l+Z.o.api.width-i
        let t := strike M (.keyed Z.keys) bit u Z.o a Z.keys.rows
        ⟨!(Z.o.omitColumn a || t.result),part+
          steps [.read,.read,.add,.add,.read,.jump,.write,.write]+
            (t.time+steps [.read,.read,.jump,.read,.write,.write,.write])⟩
    else
      let t := chooseBit M bit u i stop N
      ⟨t.result,part+steps [.read,.jump,.write]+t.time⟩

omit [Field K] in
theorem chooseBit_exact (u : V → V) (i k : ℕ) (a : M.Shows s)
    (b : ∀ i, bit i = true ↔ i ∈ D) (v : Channels N) :
    chooseBit M bit u i k N = allowRows s D u i k (bundles N) := by
  induction N generalizing k with
  | nil => rfl
  | cons X N ih =>
    obtain ⟨p,q⟩ := List.forall_mem_cons.mp v
    have hx (k : ℕ) : strike M (.keyed X.keys) bit u X.o k X.keys.rows =
        strikes s D u X.bundle k X.keys.rows := strike_exact (X:=X.bundle) u k _ a p.shows b
    rw [chooseBit,bundles,List.map_cons,allowRows]
    simp only [blocked_exact _ _ a b,ih _ q,liveRows,hx]
    simp only [Channel.bundle,bundles,decide_not]
    rfl

def maskBits (M : Mask V) (bit : V → Bool) (u : V → V) (N : List (Channel V K)) (n : ℕ) :
    Measured (Finset (Fin n)) :=
  let w := bitTable n (fun i => chooseBit M bit u i.val 0 N)
  ⟨univ.filter (fun i => w.result i),w.time⟩

omit [Field K] in
theorem maskBits_exact (u : V → V) (n : ℕ) (a : M.Shows s)
    (b : ∀ i, bit i = true ↔ i ∈ D) (v : Channels N) :
    maskBits M bit u N n = openRows s D u (bundles N) n := by
  simp only [maskBits,openRows,chooseBit_exact _ _ _ a b v]

end FastLDMI.Audit.Sites
