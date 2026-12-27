import GeneralMatching.Directed.Balance

/-! 主・副費用と、人工上限のない元の最適性の移送。 -/
namespace GM
open WM WM.Root WM.BinaryNear
open WM.Flow (Changes)
open FlowLP (cost LexOpt)
open Finset
noncomputable section

theorem table_none {A : Type} {n v : ℕ} {l : List (ℕ × A)}
    (hv : v < 2^n) (fits : ∀ a ∈ l, a.1 < 2^n) (absent : ∀ a ∈ l, v ≠ a.1) :
    Trie.get n (Trie.table n l) v = none := by
  induction l using List.reverseRecOn with
  | nil => exact Trie.get_empty ..
  | append_singleton l b ih =>
    rw [Trie.table,List.foldl_append,List.foldl_cons,List.foldl_nil,Trie.put,
      Trie.get_set_ne _ _ _ (fits b (by simp)) hv (absent b (by simp))]
    exact ih (fun a ha => fits a (by simp [ha])) (fun a ha => absent a (by simp [ha]))

namespace Directed

variable {q L : ℕ} {d : Changes} {l : Arcs} {e : Arc} {x : Arc → ℕ} {y : Item → ℕ}

theorem bank_read (shape : Shape q l) (h : Trans.Data L q (q^2) (changes q d l) (rows l)) (he : e ∈ l) :
    Leaves.val L q (bank L q l) (spare e) = 0 ∧
    Leaves.val L q (bank L q l) (used e) = second e := by
  let items := l.map (fun i => (address q (used i),second i))
  have fits : ∀ a ∈ items, a.1 < 2^(2*L) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact h.key (used_mem hi)
  have neq : ∀ a ∈ items, address q (spare e) ≠ a.1 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    intro eq
    have hs := List.inj_on_of_nodup_map h.simple (spare_mem he) (used_mem hi) eq
    have bad : 2*number e=2*number i+1 := congrArg number hs
    omega
  have same : ∀ a ∈ items, address q (used e) = a.1 → a.2 = second e := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    intro eq
    have hs := List.inj_on_of_nodup_map h.simple (used_mem he) (used_mem hi) eq
    have num : number e = number i := congrArg src hs
    have hh := List.inj_on_of_nodup_map shape.numbered he hi num
    exact congrArg second hh.symm
  have entry : (address q (used e),second e) ∈ items := List.mem_map_of_mem he
  change Trie.price (2*L) (Trie.table (2*L) items) (address q (spare e)) = 0 ∧
    Trie.price (2*L) (Trie.table (2*L) items) (address q (used e)) = second e
  simp only [Trie.price,Trie.lookup,table_none (h.key (spare_mem he)) fits neq,
    Trie.table_eq fits entry same,Option.getD,and_self]

theorem transfer (h : Shape q l) {f : Item → ℝ} {w : Arc → ℝ}
    (labels : ∀ i ∈ l, f (spare i) = 0 ∧ f (used i) = w i) (y : Item → ℕ) :
    cost (rows l).toFinset y f = cost l.toFinset (pull y) w := by
  rw [cost,h.sum_rows]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨s,u⟩ := labels i (List.mem_toFinset.mp hi)
  simp only [s,u,mul_zero,zero_add,pull]

theorem Ready.lift (h : Ready q d l) (big : 4*q ≤ 2^L) (large : 1 ≤ L)
    (opt : LexOpt front back (rows l).toFinset (Trans.rhs (q^2) (changes q d l))
      wt (Leaves.val L q (bank L q l)) y) : Best d l (pull y) := by
  have data := h.data big large
  have one (v : Item → ℕ) : cost (rows l).toFinset v wt = cost l.toFinset (pull v) first :=
    transfer h.toShape (fun _ _ => ⟨rfl,rfl⟩) v
  have two := transfer h.toShape (fun _ hi => bank_read h.toShape data hi)
  have cmp (r : Arc → ℕ) (hr : Bal d l r) :
      cost l.toFinset (pull y) first ≤ cost l.toFinset r first ∧
      (cost l.toFinset (pull y) first = cost l.toFinset r first →
        cost l.toFinset (pull y) second ≤ cost l.toFinset r second) := by
    obtain ⟨_,_,dual⟩ := h.prices
    obtain ⟨z,hz,cap,small,second_le⟩ := FlowLP.truncate hr h.cap dual
    obtain ⟨v,hv,eq⟩ := push h.toShape h.pos hz cap
    have heq (w : Arc → ℝ) : cost l.toFinset (pull v) w = cost l.toFinset z w :=
      sum_congr rfl fun i hi => by rw [eq i (List.mem_toFinset.mp hi)]
    have a := opt.min v hv
    rw [one,one,heq] at a
    refine ⟨a.trans small,fun same => ?_⟩
    have ez : cost l.toFinset z first = cost l.toFinset r first := by linarith
    have equal : cost (rows l).toFinset y wt = cost (rows l).toFinset v wt := by
      rw [one,one,heq,ez,same]
    have le := opt.second v ⟨hv,fun i hi => equal.ge.trans (opt.min i hi)⟩
    rw [two,two,heq] at le
    exact le.trans (second_le ez)
  have bal := decode_bal h.toShape h.pos opt.bal
  exact ⟨⟨bal,fun _ hy => (cmp _ hy).1⟩,fun _ hy =>
    (cmp _ hy.bal).2 (le_antisymm (cmp _ hy.bal).1 (hy.min _ bal))⟩

end Directed
end
end GM
