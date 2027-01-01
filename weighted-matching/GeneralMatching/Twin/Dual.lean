import GeneralMatching.Twin.Model

/-! 符号付き価格と輸送の間の写像。需給ベクトルの有界性から実行可能性を得る。 -/
namespace GM.Twin
open WM Finset
open Directed (Arc Arcs Weight Price)
noncomputable section

variable {q : ℕ} {d : Objective} {l : Clauses} {p : Price} {i : Clause}

def difference {V : Type} [Sub V] (z : ℕ → V) (i : ℕ) :=
  z (index (plus i)) - z (index (minus i))

theorem signed_diff {V : Type} [AddCommGroup V] (z : ℕ → V) (i : Lit) :
    signed (difference z) i = z (index i) - z (index (flip i)) := by
  rcases i with ⟨j,_|_⟩
  · rfl
  · exact neg_sub ..

theorem eval_diff {V : Type} [AddCommGroup V] (z : ℕ → V) (i : Clause) :
    eval (difference z) i =
      (z (src (left i)) - z (dst (left i))) + (z (src (right i)) - z (dst (right i))) := by
  rw [eval,signed_diff,signed_diff]
  simp only [src,dst,left,right]
  abel

theorem diff_supply (d : Objective) (z : ℕ → ℝ) :
    Directed.demand (supply d) z = aim d (difference z) := by
  rw [supply,charges_value,ledger,List.map_map]
  unfold aim Flow.effect
  apply congrArg List.sum
  exact List.map_congr_left fun i _ => mul_comm ..

theorem Bounded.transport (h : Bounded d l) : Directed.Bounded (supply d) (arcs l) := by
  intro z hz
  rw [diff_supply]
  apply h
  intro i hi
  rw [eval_diff]
  exact add_nonpos (sub_nonpos.mpr (hz _ (left_mem hi)))
    (sub_nonpos.mpr (hz _ (right_mem hi)))

theorem Shape.ready (h : Shape q d l) : Directed.Ready (2*q) (supply d) (Twin.arcs l) := by
  have hp : Directed.Integral (supply d) := by
    apply charges_integral
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hp
    exact (h.objective _ hj).2.2
  have count : (ledger d).length ≤ q := by rw [ledger,List.length_map]; exact h.size
  refine ⟨h.arcs,by have := h.positive; omega,?_,?_,hp.feasible h.bounded.transport,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,eq⟩ := charges_mem.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    rcases eq with rfl|rfl
    · exact index_lt (i:=plus j.1) (h.objective _ hj).1
    · exact index_lt (i:=minus j.1) (h.objective _ hj).1
  · rw [supply,charges_size]; omega
  · apply charges_cap (k:=q)
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (h.objective _ hj).2.1
    · rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
  · refine ⟨_,_,Directed.as_prices (z:=fun _ => 0) ?_⟩
    intro i hi
    rw [sub_self]
    rcases mem_arcs.mp hi with ⟨j,hj,rfl⟩|⟨j,hj,rfl⟩ <;> exact h.nonneg _ hj

theorem eval_add {V : Type} [AddCommGroup V] (z w : ℕ → V) (i : Clause) :
    eval (fun v => z v+w v) i = eval z i + eval w i := by
  have one (u) : signed (fun v => z v + w v) u = signed z u + signed w u := by
    unfold signed; split <;> simp [add_comm]
  rw [eval,one,one,eval,eval]
  abel

theorem project_eq (p : Price) : (fun i => project p i + project p i) =
    difference (fun v => toLex (p v)) := by
  funext i
  unfold difference project raw
  rw [←toLex_add,double_half,toLex_sub]

theorem projected (p : Price) (i : Clause) :
    eval (project p) i + eval (project p) i =
    (toLex (p (src (left i))) - toLex (p (dst (left i)))) +
    (toLex (p (src (right i))) - toLex (p (dst (right i)))) := by
  rw [← eval_add,project_eq,eval_diff]

theorem feasible (hp : Directed.Feasible (arcs l) p) : Valid l (project p) := by
  intro i hi
  apply twice_le.mp
  rw [projected]
  exact add_le_add (hp _ (left_mem hi)) (hp _ (right_mem hi))

def coefficient (x : Arc → ℕ) (i : Clause) := x (left i) + x (right i)

def tight (l : Clauses) (m : Clause → ℕ) (z : ℕ → Money) :=
  ∀ i ∈ l, m i ≠ 0 → eval z i = toLex (bound i)

end
end GM.Twin
