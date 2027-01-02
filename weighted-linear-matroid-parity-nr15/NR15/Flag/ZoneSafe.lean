import NR15.Flag.ZoneProtect
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station
open NR53 NR15.Run NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ T : ℝ}
    {ι : Type}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N}
open Menu

theorem Step.produced (w : Step s uid B e C)
    (old : support B.list false ⊆ Zone.arms K r)
    (spent : ∀ i, B.base ≤ i → i < C.base → i ∈ Zone.arms K r) :
    support C.list false ⊆ Zone.arms K r := by
  intro i p
  rcases lt_or_ge i B.base with h|h
  · have a := (w.law false).pass
    exact old (a.before _ (a.retain _ p h))
  exact spent _ h (w.output.low _ p)

theorem Step.safe (w : Step s uid B e C)
    (old : support B.list false ⊆ Zone.arms K r)
    (spent : ∀ i, B.base ≤ i → i < C.base → i ∈ Zone.arms K r)
    (act : ∀ c, e.active c ⊆ support B.list c ∪ support C.list c)
    (pin : ¬ Zone.Quiet K (named e))
    (side : ∀ c i v, e.side c i v → Zone.Quiet K i ∧ i ∉ Zone.arms K r)
    (links : ∀ i a, e.links i a → ¬Zone.Quiet K i ∧ i < named e)
    (pairs : ∀ i item a b l m, e.pair i item a b l m →
      B.base ≤ i ∧ i < C.base) : Safe K r B e C := by
  have p := w.produced old spent
  refine ⟨p,?_,pin,side,links,?_⟩
  · intro c i a
    rcases act c a with u|u
    · exact old (Mix.all_wanted u)
    exact p (Mix.all_wanted u)
  intro i item a b l m q
  have v := pairs _ _ _ _ _ _ q
  exact ⟨spent _ v.1 v.2,v⟩

end NR15.Flag.Aux.Station

