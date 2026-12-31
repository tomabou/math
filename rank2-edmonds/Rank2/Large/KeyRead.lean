import Rank2.Large.Order
import Rank2.Large.KeyDirectory

/-! Turning a pair of probed key positions into a proposal. The register
is read once. A sequence of comparisons routes its value to the static
label at the end of the path. The cost is at most linear in one key
array, even though the directory has a quadratic number of cells. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Keys
open Run Code Finset Flow
variable {l : ℕ} {X U K : Type} [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype U] [Online.Address U]
  [Field K] [DecidableEq K] {k : Keys X U l} {t : U × U → ℕ}

omit [DecidableEq K] [Online.Address X] [Online.Numbered X] [Online.Address U] in
theorem enough (k : Keys X U l) :
    Fintype.card X < 2^(Fintype.card U*2) := by
  have hm := Fintype.card_le_of_injective k.slot k.slot_inj
  rw [Fintype.card_prod] at hm
  have hp : Fintype.card U < 2^Fintype.card U := Nat.lt_two_pow_self
  rw [pow_mul,sq]
  exact (hm.trans (Nat.mul_le_mul_left _ hp.le)).trans_lt
    (Nat.mul_lt_mul_of_pos_right hp (by positivity))

def lookup (X U : Type) [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype U] [Online.Address U] : Option U → Option U →
    Flow (Directory U) (Directory U) (Option X)
  | some i,some j =>
    ((readBits (Fintype.card U*2) 0).runOn (.atIdx .arg (i,j))).bind fun a =>
      note (.addr (Online.Numbered.name X a)) (Online.Numbered.name X a)
  | _,_ => .ret none

theorem lookup_ok (hr : k.Ready t) (u v : Option U) (h : K → ℕ) :
    ∃ r : Option X, (∀ y, u = some (k.key false y) → v = some (k.key true y) → r = some y) ∧
      Holds (lookup X U u v) h t t r (Fintype.card U*6+3) 0 := by
  cases u with
  | none =>
    exact ⟨none,by simp, (ret_spec _ _ _).weaken (Nat.zero_le _) le_rfl⟩
  | some i =>
    cases v with
    | none =>
      exact ⟨none,by simp, (ret_spec _ _ _).weaken (Nat.zero_le _) le_rfl⟩
    | some j =>
      have hb : t (i,j) < 0+2^(Fintype.card U*2) := by
        rw [Nat.zero_add]
        exact (hr.1 (i,j)).trans_lt k.enough
      have ht : Meets ((Code.atIdx .arg (i,j) : Code (Directory U) Index).run h t)
          (t (i,j)) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
      have hs := (readBits_ok h (Nat.zero_le _) hb).runOn ht
      let r := Online.Numbered.name X (t (i,j))
      refine ⟨r,?_,?_⟩
      · intro y hu hv
        unfold r
        rw [Option.some.inj hu,Option.some.inj hv,← slot,hr.2,Online.Numbered.name_serial]
      · have hn : Meets ((Code.addr r : Code (Directory U) _).run h t) r 1 0 :=
          ⟨rfl,le_rfl,le_rfl⟩
        rw [lookup]
        exact (hs.bind (f := fun a => note (.addr (Online.Numbered.name X a)) (Online.Numbered.name X a))
          (note_spec hn r)).weaken (by omega) le_rfl

end Rank2.Large.Keys
