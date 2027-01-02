import NR15.WP.Meter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Source
open Atlas
variable {x₁ x₂ : Head F} {pair : Duo F} {msg : Msg F}
  {p q o : Atlas R V A} {rows : Rows}

theorem quick_update : Quick F (toll (F:=F)) update := by
  let t := fun a : Args F => depth a + cost a
  have h := quick_test.compose
    (show Fixed F (fun a : Args F => (strip a,pairAt a)) by circuit)
  have y := ((Quick.fixed t Fixed.var).pair (h.enlarge (fun _ => Nat.le_add_left _ _))).after
    quick_respond (fun _ => Nat.le_add_right _ _)
  have a : Quick F (toll (F:=F)) needed := quick_needed.enlarge (by
    intro p;unfold toll; split <;> omega)
  have e := Quick.unit (toll (F:=F))
  apply Paid.split e a
  · refine (y.app (e.pull Subtype.val) ?_).congr ?_
    · intro i; simp [toll,i.property,t]
    intro i; simp [update,i.property]
  refine (quick_monitor.app (e.pull Subtype.val) ?_).congr ?_
  · intro i; simp [toll,i.property]
  intro i; simp [update,i.property]

open Run.Flow

def gear (F : Type) [Field F] [DecidableEq F] : Gear F (State F) (Msg F) (Msg F) where
  need := need
  ready := by circuit
  update := update
  limit := toll
  pay := quick_update
  write := echo _ _ (WP.blank F)
  issue := bill_echo _ _ _ fixed_blank

def load (p : Params) := max p.2.1.1 p.2.2.1
def setup (F : Type) [Field F] (p : Params) (B : ℕ) :
    Setting (State F) (Msg F) (Msg F) :=
  ⟨fun s => s.1 = p,fun _ => 0,fun _ => True,id,(p.1.1:ℝ)+1,B,load p/p.1.2+1⟩

def act (F : Type) [Field F] [DecidableEq F] (p : Params) (B : ℕ) :=
  (gear F).step (setup F p B) (WP.blank F)

theorem limit (x : Args F) : cost x ≤ load (top x) := by
  have k (β : Bool) : (side (strip x) β).1 ≤ load (top x) := by
    unfold load strip;cases β
    · exact le_max_right _ _
    exact le_max_left _ _
  exact max_le (k _) (k _)

theorem threshold (p : Params) (d : 0 < p.1.2) (x : Args F) (e : top x = p) :
    cost x ≤ offset x * p.1.2 ∧ offset x ≤ load p/p.1.2+1 := by
  have t := Nat.mod_add_div (cost x) p.1.2
  have m := Nat.mod_lt (cost x) d
  unfold offset batch
  rw [e,Nat.succ_mul,mul_comm (cost x / p.1.2)]
  exact ⟨by omega,Nat.succ_le_succ (Nat.div_le_div_right (e ▸ limit x))⟩

end Source
end NR15.WP
