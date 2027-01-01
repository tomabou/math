import FastLDMI.DTree.Slice

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # The heavy-arm scan

Each block has length at most one plus the number of light
alternatives. Restriction to a single block loses no candidate
using that block. Comparing by distance recovers a global minimum.
-/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}

variable {m n : ℕ}

variable [DecidableEq K] {f : Access T V K} {γ : Fin m → T} {δ : Fin n → V}

variable {u : List T} {l w : List V} {r : ℕ}


def chunks (u : List T) (l : List V) (f : Access T V K) (b : ℕ) :
    ℕ → List V → Result (Option (Win T V))
  | 0,_ => ⟨none,steps [.read,.jump,.write]⟩
  | fuel+1,w =>
    let i := cutAt b w
    let j := group u l f i.value.1
    if i.value.2.isEmpty then
      ⟨j.value,i.cost+j.cost+steps [.read,.jump,.read,.read,.jump,.read,.read,.read,
        .read,.jump,.read,.read,.jump,.write]⟩
    else
      let y := chunks u l f b fuel i.value.2
      ⟨prefer j.value y.value,i.cost+j.cost+y.cost+steps [.read,.jump,.read,.read,.jump,
        .read,.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.read,.read,.read,
        .read,.jump,.read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.write]⟩

def limit (b n : ℕ) := 12000000000*(b+1)*(n+(b+1))

private theorem last_group {b n c z : ℕ}
    (a : c ≤ 6+14*(b+1)) (q : z ≤ 11500000000*(b+1)^2) :
    c+z+14 ≤ limit b n := by
  unfold limit
  nlinarith [Nat.zero_le (b*n)]

private theorem more {b n c z y : ℕ}
    (a : c ≤ 6+14*(b+1)) (q : z ≤ 11500000000*(b+1)^2)
    (h : b+1 ≤ n) (e : y ≤ limit b (n-(b+1))) :
    c+z+y+30 ≤ limit b n := by
  rw [limit,Nat.sub_add_cancel h] at e
  unfold limit
  nlinarith

theorem chunks_ok (a : u.Nodup) (b : u.length ≤ 2)
    (c : (w++l).Nodup) (d : w.length < r) (m : Exclusive A w.toFinset)
    (e : Serves f A) (t : Alt A) :
    Correct A u.toFinset (w.toFinset ∪ l.toFinset) (chunks u l f (l.length+1) r w).value ∧
    (chunks u l f (l.length+1) r w).cost ≤ limit l.length w.length := by
  induction r generalizing w with
  | zero => omega
  | succ r ih =>
    let n := l.length+1
    obtain ⟨x,v⟩ := cutAt_ok n w
    obtain ⟨g,h⟩ := group_ok a b (leave c (List.take_sublist n w))
      (List.length_take_le n w) e t
    have k : (w.take n).toFinset ∪ (w.drop n).toFinset = w.toFinset := by
      rw [← List.toFinset_append,List.take_append_drop]
    have s : Exclusive A ((w.take n).toFinset ∪ (w.drop n).toFinset) := k.symm ▸ m
    rw [chunks]
    rw [show (cutAt (l.length+1) w).value = _ from x]
    dsimp only
    split
    next i =>
      have a₁ := List.isEmpty_iff.mp i
      have a₂ : (w.take n).toFinset = w.toFinset := by simpa [a₁] using k
      refine ⟨?_,last_group v h⟩
      rwa [a₂] at g
    next i =>
      have y := List.ne_nil_iff_length_pos.mp (mt List.isEmpty_iff.mpr i)
      rw [List.length_drop] at y
      have l₀ : (w.drop n).length < r := by rw [List.length_drop]; omega
      obtain ⟨z,q⟩ := ih (leave c (List.drop_sublist n w)) l₀
        (s.mono (subset_union_right ..))
      rw [List.length_drop] at q
      refine ⟨?_,more v h (by unfold n at *; omega) q⟩
      have p := prefer_ok s g z
      rw [k] at p
      exact p

end Match

end
end FastLDMI.DTree
