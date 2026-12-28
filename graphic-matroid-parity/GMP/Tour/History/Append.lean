import GMP.Tour.History.Snapshot

/-!
# Correctness and amortized cost on the same append operation
-/

namespace GMP.Tour.History

open GMP.Cost

variable {n m Q bits t : ℕ} {G : Instance (Fin n) (Fin m)} {ids : Array ℕ}
    {d : Data} {r : Times} {onTree after : ℕ → Bool} {rot rank : ℕ → ℕ}

def appendCost (bits Q count : ℕ) :=
  updateWork bits (travelCost bits+3) count + budget bits Q + 4

namespace Snapshot

theorem push_spec (h : Snapshot G Q bits t rot onTree r d)
    (date : t+1 ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits)
    (real : Realizes G after rot rank) {x : Atlas}
    (move : Maps (room n m) (r t) rank x) (size : x.1.size ≤ Q) :
    let z := push d x
    (∃ r', Snapshot G Q bits (t+1) rot after r' z.1 ∧ ∀ s ≤ t, r' s = r s) ∧
      z.2 + credit bits Q (t+1) bits ≤ budget bits Q+3+credit bits Q t bits := by
  let r' := fun s => if s ≤ t then r s else rank
  have old : ∀ s ≤ t, r' s = r s := fun _ le => ite_eq_left le
  have last : r' (t+1) = rank := ite_eq_right (by omega)
  have base : rankAt d.1.1 = r' 0 := h.base.trans (old _ (Nat.zero_le t)).symm
  have mapping : Maps (room n m) (r' t) (r' (t+1)) x := by rwa [old _ le_rfl,last]
  have bound : ∀ s ≤ t+1, ∀ y < room n m, r' s y < room n m := by
    intro s stop y hy
    rcases stop.eq_or_lt with rfl|lt
    · rw [last]
      exact real.ordered.bound hy
    rw [old s (by omega)]
    exact h.ready.bound s (by omega) y hy
  obtain ⟨v,c⟩ := (h.ready.valid.replace old).extend mapping size h.small fit
  simp only [push,Cost.bind,Cost.add,h.header,ret]
  refine ⟨⟨r',⟨rfl,base,h.small,⟨v,date,fit,bound⟩,?_⟩,old⟩,by omega⟩
  rwa [last]

private theorem finish (h : Snapshot G Q bits t rot onTree r d)
    (date : t+1 ≤ 2^bits) (fit : (t+1)*Q ≤ 2^bits) (k : ℕ) (few : 2*k+1 ≤ Q)
    (work : Run Atlas)
    (result : (∃ rank, Realizes G after rot rank ∧ Maps (room n m) (r t) rank work.1) ∧
      work.1.1.size = 2*k+1 ∧ work.2 ≤ updateWork bits (travelCost bits+3) k) :
    let z := Cost.bind work (push d)
    (∃ r', Snapshot G Q bits (t+1) rot after r' z.1 ∧ ∀ s ≤ t, r' s = r s) ∧
      z.2 + credit bits Q (t+1) bits ≤ appendCost bits Q k + credit bits Q t bits := by
  obtain ⟨⟨rank,row,maps⟩,sz,c₁⟩ := result
  obtain ⟨v,c₂⟩ := h.push_spec date fit row maps (sz.trans_le few)
  refine ⟨v,?_⟩
  simp only [Cost.bind,appendCost]
  omega

theorem append_spec (h : Snapshot G Q bits t rot onTree r d)
    (tree : Spanning (n+1) (2*m+n) (home G) after)
    (ed : Edits (2*m+n) onTree after ids) (few : 2*ids.size+1 ≤ Q)
    (fit : (t+1)*Q ≤ 2^bits) :
    let z := History.append d ids
    (∃ r', Snapshot G Q bits (t+1) rot after r' z.1 ∧ ∀ s ≤ t, r' s = r s) ∧
      z.2 + credit bits Q (t+1) bits ≤ appendCost bits Q ids.size + credit bits Q t bits := by
  have date := (Nat.le_mul_of_pos_right (t+1) (show 0 < Q by omega)).trans fit
  have done := h.finish date fit _ few _ (update_spec h.now tree ed h.current_spec h.small)
  unfold History.append
  rw [h.header]
  exact done

end Snapshot
end GMP.Tour.History
