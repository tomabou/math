import Rank2.Internal.Price
import Rank2.Online.Address

/-! The selection rule with an explicit address order. The output
can be any witness, so no property of the old tie-breaking remains. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.OnlineLocal.First
open Internal Online
variable {A B : Wire} {I K : Type} [Field K] [DecidableEq K] [Fintype I] [Address I]
    {x : A K} {w w' h : ℕ} {g : Gauge K}

def search (p : I → Code A Flag) (q : I → Code A B) (r : Code A B) :=
  Frag.seekList p q r (ordered Finset.univ)

theorem select {p : I → Code A Flag} {a : I → Bool}
    {q : I → Code A B} {r : Code A B} {v : I → B K} {e : B K}
    (hp : ∀ i, Cost g (p i) x (a i) w h)
    (hq : ∀ i, a i = true → Cost g (q i) x (v i) w' h)
    (hr : Cost g r x e w' h) :
    ∃ y, Cost g (search p q r) x y (Fintype.card I*(w+1)+w') h ∧
      ((∃ i, a i = true ∧ y = v i) ∨ ((∀ i, a i ≠ true) ∧ y = e)) := by
  have hv := Frag.seekList_cost (p := p) (q := q) (r := r) (x := x) (h := height g)
    (w := w) (w' := w') (b := h)
    (fun i => by rw [(hp i).value]; exact (hp i).run)
    (fun i hi => by rw [(hp i).value] at hi; rw [(hq i hi).value]; exact (hq i hi).run)
    (by rw [hr.value]; exact hr.run) (ordered Finset.univ)
  rw [length_ordered,Finset.card_univ] at hv
  rcases Frag.seekList_found p q r x (ordered Finset.univ) with ⟨i,_,hi,he⟩ | ⟨hn,he⟩
  · rw [(hp i).value] at hi
    rw [(hq i hi).value] at he
    exact ⟨_,⟨hv,he.symm ▸ (hq i hi).low⟩,Or.inl ⟨i,hi,he⟩⟩
  · rw [hr.value] at he
    exact ⟨_,⟨hv,he.symm ▸ hr.low⟩,Or.inr ⟨fun i => by rw [← (hp i).value]; exact hn i (by simp),he⟩⟩

end Rank2.OnlineLocal.First
