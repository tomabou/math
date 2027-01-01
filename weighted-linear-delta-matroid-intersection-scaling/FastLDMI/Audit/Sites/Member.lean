import FastLDMI.Audit.Sites.Glue

/-!
A fresh descriptor points to both an ordered list and its inverse
dictionary. The latter implements membership without clearing a larger
array. The buffer parameter supplies arbitrary previous contents at a
fresh pair of addresses. `quick` uses a length already in scope. For
the leaf the normal is represented by a single pivot, so a read of the
normal is implemented by one index comparison. This leaves the writes
during `paint` available to install the inverse dictionary.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse

def Indexed (e : Entries V) := valid e ∧
    ∀ i, (hit e i).result = true ↔ i ∈ e.rows

def quick (e : Entries V) (x : V) : Measured Bool :=
  let j := e.table.stamp x
  if j < e.len then
    ⟨decide (e.table.back j = some x),steps [.read,.jump,.read,.jump]⟩
  else ⟨false,steps [.read,.jump,.write,.jump]⟩

theorem Indexed.quick_at {e : Entries V} (v : Indexed e) (x : V) :
    quick e x = ⟨decide (x ∈ e.rows.toFinset),4⟩ := by
  have h : hit e x = ⟨decide (x ∈ e.rows.toFinset),5⟩ := by
    exact congrArg₂ Measured.mk (Bool.eq_iff_iff.mpr (by simpa using v.2 x)) (hit_time _ _)
  unfold quick
  unfold Sparse.hit at h
  dsimp only at h ⊢
  split at h <;> rename_i y <;> simp only [y,↓reduceIte] <;>
    exact congrArg₂ Measured.mk (congrArg Measured.result h) rfl

theorem Indexed.push {e : Entries V} (v : Indexed e) (i : V) : Indexed (Sparse.push e i) := by
  refine ⟨push_valid v.1 _,fun j => ?_⟩
  rw [hit_push,v.2]
  exact List.mem_cons.symm

structure Card (V K : Type) where
  keys : Entries V
  pivot : V
  normal : V → K

def Card.label (x : Card V K) : Label V K := ⟨x.keys.rows,x.pivot,x.normal⟩
def Cards (L : List (Card V K)) := ∀ x ∈ L, Indexed x.keys

def loadSmall (z : Buffer V) : List V → Measured (Entries V)
  | [] => ⟨blank z,steps [.read,.jump,.write]⟩
  | i::l =>
    let w := loadSmall z l
    ⟨Sparse.push w.result i,w.time+steps [.read,.jump,.read,.write,.write,.add,.write,.write]⟩

theorem loadSmall_exact (z : Buffer V) (l : List V) :
    Indexed (loadSmall z l).result ∧ (loadSmall z l).result.rows = l ∧
      (loadSmall z l).time = 3+8*l.length := by
  induction l with
  | nil => simp [Indexed,loadSmall,blank,valid,hit_iff,steps]
  | cons i l ih =>
    obtain ⟨p,q,t⟩ := ih
    refine ⟨p.push _,congrArg (List.cons i) q,?_⟩
    simp only [loadSmall,t,steps,List.length_cons,List.length_nil]
    omega

def keyLeaf (K : Type) [Field K] (z : Buffer V) (v : V) (l : List V) :=
  let p := l.headD v
  let t := loadSmall z l
  (⟨⟨t.result,p,Star.unitVec K p⟩,
    t.time + steps [.read,.read,.jump,.read,.read,.jump,.write,.write,.write]⟩ :
      Measured (Card V K))

theorem keyLeaf_exact (K : Type) [Field K] (z : Buffer V) (v : V) (l : List V) :
    let u := keyLeaf K z v l
    Indexed u.result.keys ∧ u.result.label = (writeLeaf K v l).result ∧
      u.time = (writeLeaf K v l).time := by
  obtain ⟨p,q,t⟩ := loadSmall_exact z l
  refine ⟨p,?_,?_⟩
  · simp only [keyLeaf,Card.label,q,writeLeaf_result]
  simp only [keyLeaf,t,writeLeaf_time,Arms.DNS.leafFee,steps,List.length_cons,List.length_nil]
  omega

end FastLDMI.Audit.Sites
