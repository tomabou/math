import FastLDMI.Crossing.Ports

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

def target (m : Node k V → Node k V) (n : Fin (k+1)) (i : V) :=
  label (upper (m (high n i)))

def joined (m : Node k V → Node k V) (Z : Finset V) (n : Fin (k+1)) :=
  (live m Z n).filter fun i => m (high n i) = high n (target m n i)

def depart (m : Node k V → Node k V) (Z : Finset V) (n : Fin (k+1)) :=
  live m Z n \ joined m Z n

theorem joined_sub (m : Node k V → Node k V) (Z : Finset V) (n : Fin (k+1)) :
    joined m Z n ⊆ live m Z n := filter_subset _ _

theorem joined_iff : i ∈ joined m Z n ↔ i ∈ live m Z n ∧ m (high n i) = high n (target m n i) :=
  mem_filter

theorem depart_iff : i ∈ depart m Z n ↔ i ∈ live m Z n ∧ m (high n i) ≠ high n (target m n i) := by
  simp only [depart,mem_sdiff,joined_iff]; tauto

theorem target_high (e : m (high n i) = high n j) : target m n i = j := by
  simp [target,e,high,upper]

theorem target_lower (e : m (high n i) = lower a j) : target m n i = j := by
  rw [target,e]; rfl

namespace Pass
variable (r : Pass w Z m)
include r

theorem mate_join (h : i ∈ joined m Z n) :
    target m n i ∈ joined m Z n ∧ target m n (target m n i) = i := by
  obtain ⟨t,e⟩ := joined_iff.mp h
  have p := (live_iff.mp t).1
  have g := r.back p e
  have l : high n (target m n i) ∈ chosen Z := e ▸ r.mem p
  refine ⟨joined_iff.mpr ⟨live_iff.mpr ⟨l,?_⟩,?_⟩,target_high g⟩
  · intro a _; rw [g]; exact inl_ne_inr
  rw [target_high g,g]

theorem pairs (n : Fin (k+1)) : Paired (target m n) (joined m Z n) := by
  refine ⟨fun _ h => (r.mate_join h).1,fun _ h => (r.mate_join h).2,?_⟩
  intro i h e
  obtain ⟨t,d⟩ := joined_iff.mp h
  exact r.ne (live_iff.mp t).1 (by rw [d,e])

theorem contact (h : i ∈ joined m Z n) :
    atTime w i (target m n i) = n ∧ transformed w n i (target m n i) ≠ 0 := by
  obtain ⟨t,d⟩ := joined_iff.mp h
  rcases r.out t with ⟨j,g,u,v⟩|⟨a,_,j,g,_⟩
  · rw [target_high g]; exact ⟨u,v⟩
  exact (inl_ne_inr (d.symm.trans g)).elim

theorem takeoff (h : i ∈ depart m Z n) :
    ∃ a : Fin k, n = a.castSucc ∧ m (high n i) = lower a (target m n i) ∧
      change s a (target m n i) i ≠ 0 := by
  obtain ⟨t,d⟩ := depart_iff.mp h
  rcases r.out t with ⟨j,g,_,_⟩|⟨a,e,j,g,u⟩
  · exact (d (by rw [target_high g,g])).elim
  rw [target_lower g]; exact ⟨a,e,g,u⟩

theorem end_empty : depart m Z (Fin.last k) = ∅ := by
  by_contra! h
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,e,_⟩ := r.takeoff hi
  exact a.isLt.ne (congrArg (Fin.val (n:=k+1)) e.symm)

theorem move (h : i ∈ depart m Z a.castSucc) :
    m (high a.castSucc i) = lower a (target m a.castSucc i) ∧
    change s a (target m a.castSucc i) i ≠ 0 := by
  obtain ⟨b,e,u⟩ := r.takeoff h
  have g : a = b := Fin.castSucc_inj.mp e
  exact g.symm ▸ u

end Pass


end
end FastLDMI.Crossing
