import NR15.Tier.OfSync
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reel
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Filtered NR15.Log
open Branched Branched.Refill Postorder Postorder.Split Contacts.Remap
open NR53.Repair.Actual.Middle.Transit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l b t r a d o j : ℕ} [NeZero n]
  {i : Fin n} {e : Fin m ↪ Fin n} {c : Postorder.Split.Table}
  {κ κ' : Replace.Packet F} {μ : Fin n → Prop}
  {u : Moves F} {z : Log.Book F} {p : Mem ℕ} {x : Grid F}
  {A B G : Matrix (Fin n) (Fin n) F}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}

variable {L L' : Log.Pair F} {U V : Set (Fin n)} {A' B' D : Matrix (Fin n) (Fin n) F}


def Content (e : Fin m ↪ Fin n) (κ : Replace.Packet F) (b l : ℕ) :=
  b+l ≤ κ.1 ∧ ∀ k < l, Old.area n κ (b+k) ⊆ Set.range e

theorem Content.localizes (v : Content e κ b l) (h : Orderly n κ) :
    Forest.Block (Set.range e) (full n κ b l) := by
  refine block_chain ?_
  intro k a
  exact Inside.widen (h.localAt _ ((Nat.add_lt_add_left a _).trans_le v.1)) (v.2 _ a)

theorem Content.units (v : Content e κ b l) (h : Orderly n κ) :
    IsUnit (full n κ b l) :=
  Filtered.unit (fun k a _ => h.unit _ ((Nat.add_lt_add_left a _).trans_le v.1))

theorem Content.lives (v : Content e κ b l) (h : Orderly n κ) : Lives e κ b l := by
  intro o t r i w
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  exact v.2 k (by omega) (inside_delta (h.localAt _ (r.trans_le v.1)) w)

theorem Content.rest (p : Alike κ κ' μ) (v : Content e κ' b l) :
    Content e κ b l := by
  refine ⟨v.1.trans_eq p.size.symm,?_⟩
  intro k a i r
  have h := p.flags _ ((Nat.add_lt_add_left a _).trans_le (v.1.trans_eq p.size.symm)) i
  apply v.2 k a
  exact h.symm.trans r

theorem Content.cold (p : Alike κ κ' μ) (v : Content e κ b l)
    (u : ∀ i ∈ Set.range e, ¬ μ i) :
    full n κ b l = full n κ' b l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have g := ih ⟨by have := v.1;omega,fun k a => v.2 k (Nat.lt_succ_of_lt a)⟩
    have y : step n κ (b+l) = step n κ' (b+l) := by
      refine p.same _ (by have := v.1;omega) ?_
      rintro ⟨i,t,r⟩
      exact u i (v.2 l (Nat.lt_succ_self l) r) t
    unfold full at g ⊢
    rw [taken (A:=fun _ => True) trivial,taken (A:=fun _ => True) trivial,y,g]

end NR15.Reel
