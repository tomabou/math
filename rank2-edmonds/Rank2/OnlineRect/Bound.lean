import Rank2.OnlineRect.Strip
import Rank2.OnlineRect.Contract

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRect
open Online Online.Ordinal
open MM Code Forest.Stripe
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Fintype T] {L : ℕ}

theorem contract_ok [Numbered T] {p : Product I J (Fin d)} (hp : Valid p w H)
    (hb : Budget m b d L) (hk : 0 < k) (hi : Fintype.card I ≤ m)
    (hj : Fintype.card J ≤ b) (ht : Fintype.card T ≤ k*d) :
    Valid (contract (T:=T) p k) (k*w+52*(k*L)) (H+k) := by
  have hh := Numbered.size_card.trans_le ht
  have hv := valid_pad (Function.Embedding.refl I) (Function.Embedding.refl J) (strip hh)
    (joined_ok hp k)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  have he := hb.inflate hk
  have h₁ := matCost_le ((Nat.mul_le_mul_right (k*d) hi).trans he.left) (hi.trans he.large)
  have h₂ := matCost_le ((Nat.mul_le_mul_left (k*d) hj).trans he.right) he.narrow
  have h₃ := matCost_le ((Nat.mul_le_mul hi hj).trans he.outer) (hi.trans he.large)
  have h₄ := shared_bound (w := w) hb hk hi hj
  rw [contract_eq p hh]
  exact hv.weaken (by omega) le_rfl

theorem strip_ok [Address I] {p : Product (Fin d) J T} (hp : Valid p w H)
    (hb : Budget m b d L) (hk : 0 < k) (hi : Fintype.card I ≤ k*d)
    (hj : Fintype.card J ≤ m) (ht : Fintype.card T ≤ b) {g : ℕ → ℕ} (hg : g (Fintype.card I) = k) :
    Valid (stripOut (I:=I) g p) (k*w+40*(k*L)) H ∧
    Valid (stripIn (I:=I) g p) (k*w+64*(k*L)) H := by
  let v := Names.fixed I
  have h : v.n ≤ k*d := v.count.trans_le hi
  have hv := valid_pad (link v h) (Function.Embedding.refl J) (Function.Embedding.refl T)
    (pieces_ok hp k)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hv
  have he := (hb.inflate hk).roll
  have h₁ := matCost_le ((Nat.mul_le_mul_left (k*d) ht).trans he.left) he.large
  have h₂ := matCost_le ((Nat.mul_le_mul ht hj).trans he.right) (ht.trans he.narrow)
  have h₃ := matCost_le ((Nat.mul_le_mul hi hj).trans he.outer) (hi.trans he.large)
  have hr := Nat.le_mul_of_pos_right k hb.pos
  have hd := he.large
  simp only [Nat.mul_add k,← Nat.mul_assoc] at hv
  have hl : Valid (stripOut (I:=I) g p) (k*w+40*(k*L)) H := by
    have hx : g v.n = k := by rwa [v.count]
    unfold stripOut stackAt
    rw [show g (Names.fixed I).n = k from hx,dite_eq_left h,stack_eq]
    exact hv.weaken (by omega) le_rfl
  have h₄ := matCost_le ((Nat.mul_le_mul hi ht).trans he.left) (hi.trans he.large)
  have h₅ := matCost_le ((Nat.mul_le_mul hj hi).trans he.swap.outer) (hj.trans he.middle)
  exact ⟨hl,(swap_ok hl).weaken (by omega) le_rfl⟩

end Rank2.OnlineRect

