import Rank2.Internal.BankLaws

/-! A general simulation result for the original programs. Every
executed array access, including construction, is now charged at the
level of path copying on binary trees. The arithmetic does not change. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank

variable {K : Type} [Field K] [DecidableEq K] {A B : Wire} {N : ℕ}

theorem sound (p : Code A B) (h : K → ℕ) {x : Device A K} {y : A K}
    (ha : Agrees N A x y) :
    Valid N (Agrees N B) (run h p x) (p.run h y) := by
  induction p <;> rw [run,Code.run]
  case arg => exact .pure ha
  case fst => exact .pure ha.1
  case snd => exact .pure ha.2
  case seq ih ij => exact (ih ha).bind fun _ _ s => ij s
  case keep ih ij => exact (ih ha).bind fun _ _ s => ij ⟨ha,s⟩
  case pair ih ij =>
    exact (ih ha).bind fun _ _ s => (ij ha).bind fun _ _ t => .pure ⟨s,t⟩
  case cond ih ip iq =>
    apply (ih ha).bind
    intro a b hab
    change a = b at hab
    subst b
    apply Valid.tick
    cases a
    · exact iq ha
    · exact ip ha
  case read ih ij =>
    apply (ih ha).bind
    intro v z hv
    apply (ij ha).bind
    intro a b hab
    change a = b at hab
    subst b
    exact .read hv _
  case write ih ij ik =>
    apply (ih ha).bind
    intro v z hv
    apply (ij ha).bind
    intro a b hab
    change a = b at hab
    subst b
    exact (ik ha).bind fun _ _ hc => .write hv _ hc
  case tab ih => exact .tab fun i => ih i ha
  all_goals
    repeat' first
      | apply Valid.step; rfl
      | (rename_i ih ij; apply (ih ha).bind; intro a b hab
         change a = b at hab; subst b
         apply (ij ha).bind; intro a b hab
         change a = b at hab; subst b)
      | (rename_i ih; apply (ih ha).bind; intro a b hab
         change a = b at hab; subst b)

theorem simulation (p : Code A B) (h : K → ℕ) {x : Device A K} {y : A K}
    (ha : Agrees N A x y) (hw : (p.run h y).work ≤ N) :
    Agrees N B (run h p x).val (p.run h y).val ∧
      (run h p x).work ≤ (12*N.size+4)*(p.run h y).work ∧
      (run h p x).peak ≤ (p.run h y).peak := sound p h ha hw

end Rank2.Bank
