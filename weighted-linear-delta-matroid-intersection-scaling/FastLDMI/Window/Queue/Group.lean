import FastLDMI.Window.Queue.Payload

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Queue
open Batched (Line)
variable {K V : Type} [Field K] [DecidableEq V] {i j h : V} {r : V → K}
  {l₀ l₁ : List (Line V K)} {v : Axis V} {n k b H N : ℕ} {d : MM.Bank} {ε C : ℝ}
  {Y X A B : Matrix V V K} {c : Bool}
variable {a p : Slot V K} {l m : List (Slot V K)}

def link (a : Slot V K) (u : V → K) : Line V K := ⟨u,a.row,a.zone⟩

inductive Wires : List (Slot V K) → List (Line V K) → List (Line V K) → Prop where
  | start : Wires [] [] []
  | add {l u v} (z : Wires l u v) (a : Slot V K) (x : V → K) :
      Wires (a::l) (if a.rise then link a x :: u else u)
        (if a.rise then v else link a x :: v)

namespace Wires

variable (w : Wires l l₀ l₁)
include w

omit [Field K] [DecidableEq V] in
theorem length : l₀.length + l₁.length = l.length := by
  induction w with
  | start => rfl
  | add _ a x ih => cases h : a.rise <;> simp [ih,add_comm,add_left_comm,add_assoc] <;> omega

omit [Field K] [DecidableEq V] in
theorem find : (∀ y ∈ l₀, ∃ a ∈ l, a.rise = true ∧ ∃ x, y = link a x) ∧
    (∀ y ∈ l₁, ∃ a ∈ l, a.rise = false ∧ ∃ x, y = link a x) := by
  induction w with
  | start => simp
  | add _ a x ih =>
    constructor
    · intro y h
      by_cases u : a.rise
      · rw [if_pos u,List.mem_cons] at h
        rcases h with rfl | h
        · exact ⟨a,List.mem_cons_self,u,x,rfl⟩
        obtain ⟨p,t,v⟩ := ih.1 _ h
        exact ⟨p,List.mem_cons_of_mem _ t,v⟩
      rw [if_neg u] at h
      obtain ⟨p,t,v⟩ := ih.1 _ h
      exact ⟨p,List.mem_cons_of_mem _ t,v⟩
    intro y h
    by_cases u : a.rise
    · rw [if_pos u] at h
      obtain ⟨p,t,v⟩ := ih.2 _ h
      exact ⟨p,List.mem_cons_of_mem _ t,v⟩
    rw [if_neg u,List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a,List.mem_cons_self,by simpa using u,x,rfl⟩
    obtain ⟨p,t,v⟩ := ih.2 _ h
    exact ⟨p,List.mem_cons_of_mem _ t,v⟩

theorem count (j : V) : Batched.count l₀ j + Batched.count l₁ j = mass l j := by
  induction w with
  | start => rfl
  | add _ a x ih =>
    rw [mass_cons]
    cases u : a.rise <;> simp only [u,if_true,Bool.false_eq_true,if_false,Batched.count_cons,link] <;>
      omega

omit [Field K] [DecidableEq V] in
theorem ordered (g : l.Pairwise compatible) :
    l₀.Pairwise (fun x y => Batched.Refines y x) ∧
    l₁.reverse.Pairwise (fun x y => Batched.Refines y x) := by
  rw [List.pairwise_reverse]
  induction w with
  | start => simp
  | add t a x ih =>
    obtain ⟨h,u⟩ := List.pairwise_cons.mp g
    obtain ⟨q,r⟩ := ih u
    by_cases v : a.rise
    · rw [if_pos v,if_pos v]
      refine ⟨List.pairwise_cons.mpr ⟨?_,q⟩,r⟩
      intro y m
      obtain ⟨b,j,s,w,rfl⟩ := t.find.1 y m
      have e := h b j (v.trans s.symm)
      rw [if_pos v] at e; exact e
    rw [if_neg v,if_neg v]
    refine ⟨q,List.pairwise_cons.mpr ⟨?_,r⟩⟩
    intro y m
    obtain ⟨b,j,s,w,rfl⟩ := t.find.2 y m
    have e := h b j ((Bool.eq_false_iff.mpr v).trans s.symm)
    rw [if_neg v] at e; exact e

end Wires

end Queue

end
end FastLDMI.Gliding
