import FastLDMI.TS2.Front.SweepCost

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

structure Choice (w : V → ℕ) (A : Matrix V (Fin n) K) (D : Finset V)
    (P : Picks V K n) : Prop where
  unique : (P.map Prod.fst).Nodup
  bound : P.length ≤ n
  marks : ∀ p ∈ P, p.1 ∈ D
  dual : ∀ p ∈ P, ∀ q ∈ P, A p.1 ⬝ᵥ q.2 = if p.1 = q.1 then 1 else 0
  test : ∀ q, ∀ i ∈ D, A i ⬝ᵥ q ≠ 0 → ∃ p ∈ P, A p.1 ⬝ᵥ q ≠ 0 ∧ w i ≤ w p.1

theorem choice {D : Finset V} (h : Sorted D w L) (u : Basis w A L P) : Choice w A D P := by
  refine ⟨h.uniq.sublist u.earlier,u.count,
    fun p m => h.mem.mp (u.earlier.subset (List.mem_map.mpr ⟨_,m,rfl⟩)),u.dual,?_⟩
  intro q i m t
  obtain ⟨j,l,v,w⟩ := u.test q i (h.mem.mpr m) t
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp l
  exact ⟨_,b,v,w⟩

def choose (s : Seed) (A : Matrix V (Fin n) K) (w : V → ℕ) (k m : ℕ) (L : List V) := do
  let Z ← Buckets.sort k L w
  sweep s A m Z

theorem choose_ok {c : ℕ} (f : Fit s K n c) (u : L.Nodup)
    (g : ∀ i ∈ L, w i < k) (h : L.length ≤ m) (A : Matrix V (Fin n) K) :
    Choice w A L.toFinset (choose s A w k m L).val ∧
      (choose s A w k m L).time ≤ 15+k*23+L.length*49+(400+c)*(L.length+n)*n := by
  obtain ⟨z,t⟩ := Buckets.sort_ok u g
  have len := z.length.trans (List.toFinset_card_of_nodup u)
  obtain ⟨a,l⟩ := sweep_ok f z.uniq z.sorted (len.le.trans h) A
  rw [len] at l
  rw [choose,bind_val,bind_time]
  exact ⟨choice z a,by omega⟩

def keys (P : Picks V K n) := (P.map Prod.fst).toFinset

def code (P : Picks V K n) (i : Fin P.length) := (P.get i).1
def back (P : Picks V K n) (i : Fin P.length) := (P.get i).2

theorem code_range (P : Picks V K n) : univ.image (code P) = keys P := by
  ext x
  simp only [mem_image,mem_univ,true_and,keys,List.mem_toFinset,List.mem_map]
  exact ⟨fun ⟨i,u⟩ => ⟨_,List.get_mem P i,u⟩,fun ⟨p,a,b⟩ => by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp a
    exact ⟨i,b⟩⟩

namespace Choice
variable {D : Finset V} (t : Choice w A D P)
include t

theorem inj : Function.Injective (code P) := by
  intro i j e
  let k : Fin P.length → Fin (P.map Prod.fst).length := Fin.cast (List.length_map _).symm
  have m (l : Fin P.length) : (P.map Prod.fst).get (k l) = code P l := by simp [code,k]
  rw [←m,←m] at e
  have u := congrArg Fin.val (t.unique.get_inj_iff.mp e)
  exact Fin.ext u

theorem subset : keys P ⊆ D := by
  intro i v
  obtain ⟨p,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp v)
  exact t.marks _ m

theorem hit (q : Fin n → K) (e : x ∈ D) (r : A x ⬝ᵥ q ≠ 0) :
    ∃ i, A (code P i) ⬝ᵥ q ≠ 0 ∧ w x ≤ w (code P i) := by
  obtain ⟨p,m,v,c⟩ := t.test q x e r
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨i,v,c⟩

theorem unit (i j : Fin P.length) :
    A (code P i) ⬝ᵥ back P j = if i = j then 1 else 0 := by
  have r : A (code P i) ⬝ᵥ back P j = if code P i = code P j then 1 else 0 :=
    t.dual _ (P.get_mem i) _ (P.get_mem j)
  simpa only [t.inj.eq_iff] using r

end Choice

end Front

end
end FastLDMI.TS2
