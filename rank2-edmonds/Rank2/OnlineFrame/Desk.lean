import Rank2.OnlineFrame.Filter

/-! A range and a bidirectional directory share a single generation
pass. Every subsequent enumeration is an already paid list of keys. -/
set_option autoImplicit false
namespace Rank2.OnlineFrame
open Online Address
variable {I : Type} [Address I]

structure Desk (I : Type) [Address I] where
  list : Range I
  rows : Packed I

def identify (l : Range I) : Run (Desk I) :=
  let a := l.index
  .step ⟨l,a.val⟩ (a.work+16)

theorem identify_cost [Fintype I] (l : Range I) :
    (identify l).work ≤ span I + 48*Fintype.card I + 80 :=
  Nat.add_le_add_right l.index_ok.1 _

variable [Listing I] [Fintype I] {n : ℕ}

def typed (P : I → Prop) [DecidablePred P] : Run (Desk (Subtype P)) :=
  chain (filterRange P) identify

theorem filter_upper (P : I → Prop) [DecidablePred P]
    (hf : Listing.fee I ≤ 40) (hn : Fintype.card I ≤ n) :
    (filterRange P).work ≤ 21000 * limit n * (n+1) := by
  apply (filter_work P).1.trans
  unfold listCost
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply Nat.mul_le_mul _ (Nat.succ_le_succ hn)
  exact Nat.mul_le_mul (by omega) (limit_mono hn)

theorem typed_cost (P : I → Prop) [DecidablePred P]
    (hf : Listing.fee I ≤ 40) (hn : Fintype.card I ≤ n) (hs : span I ≤ n) :
    (typed P).work ≤ 22000 * limit n * (n+1) ∧ (typed P).peak = 0 := by
  have h := filter_upper P hf hn
  have h₂ := identify_cost (filterRange P).val
  have h₃ : Fintype.card (Subtype P) ≤ n := (Fintype.card_subtype_le P).trans hn
  have h₄ := Nat.mul_le_mul_right (n+1) (show 1 ≤ limit n by unfold limit;omega)
  have he : span (Subtype P) = span I := rfl
  refine ⟨?_,rfl⟩
  change (filterRange P).work+(identify (filterRange P).val).work+16 ≤ _
  rw [Nat.mul_assoc] at h ⊢
  omega
end Rank2.OnlineFrame
