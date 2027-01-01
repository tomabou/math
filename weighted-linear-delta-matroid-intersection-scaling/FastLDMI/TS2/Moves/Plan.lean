import FastLDMI.TS2.Moves.Code

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Moves

open Physical
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M J : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D U F : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m r : ℕ} {d : Fin a → V} {e : Fin n → V} {γ : V → Fin a}
    {X Y : Info V K} {z y z₀ : State a K}

open Atlas
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time)
variable [DecidableEq K]

variable {ρ : Fin n → Fin a} {k : Fin n}

variable {E : ℕ} {o : Local.Desk K} {p : Physical.Place a n m}

def Post (d : Fin a → V) (γ : V → Fin a) (mode : Bool) (P : Input V K)
    (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (z : State a K) (l : ℕ) (r : Write.Package a K) :=
  Kept d C z r.1 ∧ Solved mode P C h q L (snap d γ r.1) ∧
  r.1.grade = z.grade + Clock.delta r.2 ∧ r.2.length ≤ l

theorem single {Q : Job a K} (p :
    (op o mode Q.1 (Clock.replies z.grade Q.2) z).Ensures
      (Post d γ mode P C h q L z (Clock.load Q)) (fee E (Clock.load Q))) :
    Single d γ mode P C h q L o E z Q :=
  ⟨_,p.1.1,p.1.2.1,⟨⟨rfl,p.1.2.2⟩,p.2⟩⟩

theorem atom (a₀ : o.Valid mode a E) (t : Leaf.Place C d e ρ k h)
    (b : Atlas.Grid D d γ) (p : Leaf.Pending d C z)
    (w : Leaf.Form P C h q L) (u : Alt P.mat) (v : Honest P) :
    Single d γ mode P C h q L o E z (sprout ρ k) := by
  apply single
  rw [leaf_load]
  change (Leaf.action ρ k z).Ensures _ _
  have j := t.size w
  apply Pulse.Ensures.mono (n:=1500*(a+1))
  · apply Pulse.Ensures.post (Leaf.action_ok t.inj k z j)
    rintro y ⟨r,h',l⟩
    have m := Leaf.bud t b p r q L
    refine ⟨kept t.span t.table r.toFixed,?_,h',by omega⟩
    cases mode
    · cases w with
      | point x => exact Ordinary.point m u v x
      | pair x => exact Ordinary.pair m u v x
    cases w with
    | point x => exact m.point u v x
    | pair x => exact m.pair u v x
  unfold fee
  have := a₀.space
  omega

theorem node (a₀ : o.Valid mode a E) (u : Atlas.Linked mode P C D d γ e x h φ L p z)
    (b : Atlas.Grid D d γ) (t : Arbor.Branch P C h q M l φ x L)
    (c : Alt P.mat) (n₀ : Honest P) :
    Single d γ mode P C h q M o E z (fork p d x h φ) := by
  apply single
  rw [fork_load]
  have r := Branch.action_ok a₀ u b t c n₀
  exact r.mono (by unfold fee;gcongr;omega)

end Moves

end
end FastLDMI.TS2
