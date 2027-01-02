import NR15.Root.MdPressed
import NR15.Root.MdHold
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Weave
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m t o i k : ℕ}
  {Q : FamilyOut F (Fin n)} {c : Upper (Fin n)}
  {π p s : Fin n → ℤ} {ρ : Fin n → Fin n} {χ : Fin n → Bool} {r : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {V : Grid F} {K H : Form F (Fin n → F)}
  {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {a b : Slip F (Fin n)} {X Y : List (Slip F (Fin n))} {L : Set (Fin n)}
  {lit : Mem Bool} 

/-- Every explicit node and every dormant frontier has at least three axes. -/
def Strong : Upper (Fin n) → Prop
  | .real a => a.nodes = 0
  | .cut _ a => ¬Tiny a.zone
  | .merge a b => Strong a ∧ Strong b
  | .rise _ a => Strong a ∧ ¬Tiny a.zone

variable {d : Upper (Fin n)} {J : Type} [Fintype J] [DecidableEq J]
  {Γ : J → Upper (Fin n)} {S : Finset J}

theorem Strong.ripe (g : Strong c) : Ripe c := by
  induction c with
  | real => exact g
  | cut => trivial
  | merge _ _ i j => exact ⟨i g.1,j g.2⟩
  | rise _ _ i => exact i g.1

theorem Strong.move (v : Upper.Align.Motion c d) (g : Strong c) : Strong d := by
  induction v with
  | stay => exact g
  | next _ _ i j => exact j (i g)
  | join _ _ i j => exact ⟨i g.1,j g.2⟩
  | lift v i => exact ⟨i g.1,v.props.1 ▸ g.2⟩
  | unit => exact ⟨rfl,g⟩
  | rotate => exact ⟨⟨g.1,g.2.1⟩,g.2.2⟩
  | trade => exact ⟨⟨g.1.1,g.2⟩,g.1.2⟩

theorem Strong.fill (v : Fills Γ c d S) (u : ∀ i ∈ S, Strong (Γ i))
    (g : Strong c) : Strong d := by
  induction v with
  | real => exact g
  | @cut l β j e => exact ⟨u j (Finset.mem_singleton_self _),e ▸ (show ¬Tiny β.zone from g)⟩
  | merge _ _ _ i j =>
    exact ⟨i (fun _ x => u _ (Finset.mem_union_left _ x)) g.1,
      j (fun _ x => u _ (Finset.mem_union_right _ x)) g.2⟩
  | rise a i => exact ⟨i u g.1,a.zone ▸ g.2⟩

theorem expose (v : Fills Γ c d S) (g : Strong d) : Strong c ∧ ∀ i ∈ S, Strong (Γ i) := by
  induction v with
  | real => exact ⟨g,by simp⟩
  | @cut l β j e =>
    exact ⟨show ¬Tiny β.zone by rw [e];exact g.2,by intro i h;rw [Finset.mem_singleton.mp h];exact g.1⟩
  | merge _ _ _ i j =>
    obtain ⟨x,y⟩ := i g.1
    obtain ⟨z,w⟩ := j g.2
    exact ⟨⟨x,z⟩,fun k a => (Finset.mem_union.mp a).elim (y k) (w k)⟩
  | rise a i =>
    obtain ⟨x,y⟩ := i g.1
    exact ⟨⟨x,a.zone.symm ▸ g.2⟩,y⟩

theorem Strong.wide (g : Strong c)
    (v : Upper.Kept κ.Known r o c ρ π p s Q A₀)
    (k : ℕ) (a : o ≤ k) (b : k < o+c.nodes) :
    ¬Tiny {i | κ.zone k i} := by
  induction v with
  | real =>
    rw [Upper.nodes,g,Nat.add_zero] at b
    omega
  | cut => rw [Upper.nodes] at b;omega
  | @merge o c d _ _ _ _ _ _ _ _ _ _ _ i j =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    by_cases q : k < o+c.nodes
    · exact i g.1 a q
    exact j g.2 (le_of_not_gt q) b
  | @raise o c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e i =>
    rw [Upper.nodes,← Nat.add_assoc] at b
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with u|rfl
    · exact i g.1 a u
    rw [show {i | κ.zone (o+c.nodes) i} = c.zone from Set.ext e.area]
    exact g.2
  | adjust _ _ _ i => exact i g a b

theorem strong_of_wide (w : WideAt κ)
    (v : Upper.Kept κ.Known r o c ρ π p s Q A₀)
    (a : Ripe c) (e : ∀ l β, c.Site l β → ¬Tiny β.zone) : Strong c := by
  induction v with
  | real => exact a
  | cut => exact e _ _ ⟨rfl,rfl⟩
  | merge _ _ _ i j =>
    exact ⟨i a.1 (fun _ _ h => e _ _ (.inl h)),j a.2 (fun _ _ h => e _ _ (.inr h))⟩
  | @raise o c _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ t i =>
    have y : {i | κ.zone (o+c.nodes) i} = c.zone := Set.ext t.area
    exact ⟨i a e,y ▸ w _ t.valid⟩
  | adjust _ _ _ i => exact i a e

theorem Strong.full (g : Strong c)
    (v : Upper.Kept (orderTag n μ).Known r 0 c ρ π p s Q A₀)
    (t : μ.1 = c.nodes) : Wide n μ :=
  fun k h => g.wide v k (Nat.zero_le _) (by rwa [zero_add,← t])

end NR15.Root.Weave
