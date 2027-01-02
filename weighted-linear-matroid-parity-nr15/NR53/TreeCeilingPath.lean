import NR53.TimedReadRelease

/-! A path may contain unary nodes. Each counted level removes one positive pivot record somewhere in the same forest. -/
/-! An old branch is addressed by the depth down from the top and a single pivot read from the saved stack. -/
set_option linter.unusedSectionVars false
set_option autoImplicit false
noncomputable section
namespace NR53.Phys.BranchOrder
open Finset Front Bands Packing
variable {F : Type} [Field F] {n m d t r s b : ℕ}
  {γ : Fin n → Bool} {h : Fin n → Pile F} {L : Set (Fin n)}
  {i j k : Fin n} {x : Cabinet F} {I : Type*} {T : I → ℝ}
open Reader.Collect Skew Skew.Hubs
open Classical

def tallyLeads (h : Fin n → Pile F) (p : Fin n → ℕ) :=
  ∑ i, Pile.leads (h i) i.val (p i)

def older (h : Fin n → Pile F) := fun i => (Pile.top (h i)).2.1

theorem less_leads {p : Fin n → ℕ} (y : 0 < (h j).2.1) (u : p j = j.val) :
    tallyLeads (lower h) (older h) < tallyLeads h p := by
  have a (i : Fin n) (_ : i ∈ univ) :
      Pile.leads (lower h i) i.val (older h i) ≤ Pile.leads (h i) i.val (p i) := by
    rcases Nat.eq_zero_or_pos (h i).2.1 with g|g
    · rw [Pile.no_lead (h:=lower h i) (show (h i).2.1 - 1 = 0 by omega)]
      exact Nat.zero_le _
    rw [Pile.leads_pop g];exact Nat.le_add_right ..
  refine sum_lt_sum a ⟨j,mem_univ _,?_⟩
  rw [Pile.leads_pop y,ite_eq_left u]
  exact Nat.lt_succ_self _

theorem height_le {p : Fin n → ℕ} (a : Bands.Tree γ h L j)
    (y : i ∈ L) (g : p j = j.val) (r : t ≤ (h i).2.1) :
    t ≤ tallyLeads h p := by
  induction t generalizing h L j p with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    cases a with
    | flat z _ f => rw [f i y] at r;omega
    | more u _ q e v _ =>
      let k : Fin n := ⟨_,e i y⟩
      have b : i ∈ childAt h L k := ⟨y,rfl⟩
      have x := v k ⟨_,b⟩
      have z : older h k = k.val := x.here.2
      have l : t ≤ (lower h i).2.1 := by change t ≤ (h i).2.1 - 1;omega
      exact Nat.lt_of_le_of_lt (ih x b z l) (less_leads (q j u) g)

end NR53.Phys.BranchOrder
