import NR53.GrebeOwners
import NR53.GrebeReturn
import NR53.FirecrestDimension
import NR53.FirecrestActual

/-! The two-singleton instance cut out by a shortest success satisfies the branching inequality for its actual two-pass output. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Groups
open Matrix Finset Force Skew Skew.Hubs Wedge Wedge.Recover Substitute Substitute.Pool
open Pins
variable {F H U : Type} [Field F] [DecidableEq F] {N p : ℕ} {x : Deck}
  {D : Family F (Fin N) U} {R : Hubs D H} {S : Set H} {T : Finset U}
  {P s : Fin N → ℤ} {Q : H → Tagged F (Fin N) (Fin p)}
  {z d : Fin N → F} {E : Grid F}
  {X Y : Pool F} {g f : Child F IDs} {o : Results F IDs}
variable [Fintype U] [DecidableEq U]
  {A B : Mem (Space F (Fin N) ↥T)}
  {e : Fin X.n ⊕ Fin X.n ≃ Gates ↥T}
variable {block : H → Set (Fin p)} {cost : Fin p → ℤ} {α : ℝ}

theorem node_charge
    (t : (R.inputRow d).success z T)
    (w : Indispensable (R.inputRow d) z T)
    (u : (targets R T P s Q).internal.Given X Y A B e noneChosen noneChosen g f)
    (v : Pool.Solved X Y E noneChosen noneChosen g f o)
    (m : Display X Y A B (Recover.combined (matrixForm D.form) d z) E)
    (a : (targets R T P s Q).internal.Placed X Y e)
    (l : Wedge.confined R S T)
    (prices : ∀ i, i ∈ S → Recover.Priced (Q i) (block i) cost)
    (dis : S.PairwiseDisjoint block)
    (small : ∀ i, i ∈ S → UnitAtEmpty (Q i)) (h : 1 ≤ α) :
    excess α T.card + Pool.charges p X.n Y.n o (excess α) ≤
      excess α (chosen p (collect p X.n o)).card := by
  have n := live_slots t w u v m
  let c := targets R T P s Q
  let r := c.internal.returned e o
  have j : ∀ i, c.correct i (r i) := u.genuine v
  let τ := fun i : ↥T => R.tag i
  have f : ∀ i, Q (τ i) (chosen p (r i).2.2) = c.member i (r i).2.2 := fun _ => rfl
  have y : Function.Injective τ := distinct_tag t.inj
  have b : 0 < Fintype.card ↥T := by rw [Fintype.card_coe]; exact success_pos t
  rw [← Fintype.card_coe]
  exact charge_forest h u.dim a v b
    (Channels.split_ids j f y (fun i => l _ i.property) prices dis)
    (Channels.nonempty_ids j f (fun i => small _ (l _ i.property)) n)

/-! A local inequality quantified over all genuine child replies. It is applied only after both substitutions have executed. -/
section
variable {m : Grid F}

def Distributes {V : Type} (x : Deck) (c : Channels F IDs V N) (r : V → Fin N)
    (m : Grid F) (p u : ℕ) : Prop :=
  ∀ g, Replies c r g → ∀ o, Pool.Solved (x.pool true F) (x.pool false F) (x.table m)
    noneChosen noneChosen (callbacks x g true) (callbacks x g false) o →
      ∀ s : ℝ, 1 ≤ s →
        excess s u + Pool.charges p (x.n true) (x.n false) o (excess s) ≤
          excess s (chosen p (collect p (x.n true) o)).card

theorem two_budget
    (t : (R.inputRow d).success z T)
    (w : Indispensable (R.inputRow d) z T)
    (l : Wedge.confined R S T)
    (q : Two x (targets R T P s Q) (tips R T) m D.B d z)
    (blank : ∀ i, i ∈ S → Q i ∅ 0 0 1 1)
    (prices : ∀ i, i ∈ S → Recover.Priced (Q i) (block i) cost)
    (dis : S.PairwiseDisjoint block)
    (small : ∀ i, i ∈ S → UnitAtEmpty (Q i)) :
    x.n true = T.card+1 ∧
    Distributes x (targets R T P s Q) (tips R T) m p T.card := by
  refine ⟨by simpa using q.width.1,?_⟩
  intro γ y o h β b
  let c := targets R T P s Q
  have a : Deck.Responds x (addr c (tips R T)) c c.internal (callbacks x γ) := by
    refine y.accept (fun _ => rfl) ?_
    intro i
    change Q _ (chosen p noneChosen) 0 0 1 1
    have e : chosen p noneChosen = ∅ := by ext; simp [noneChosen]
    rw [e]
    exact blank _ (l _ i.property)
  have d := q.named.square q.physical q.regular
  exact node_charge t w (q.model.given a q.named d) h q.physical.display
    (q.model.placed q.named d) l prices dis small b

end

end NR53.Recovery.Groups
