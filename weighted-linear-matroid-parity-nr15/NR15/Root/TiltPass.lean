import NR15.Root.TiltTurn

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tilt
open NR53 Finset
open NR15.Root.Index (Job)
open NR15.DP NR15.Root.Relay
variable {F : Type} [Field F] {P Q R V E S T : Finset ℕ} {A B C Y : Columns F}
    {a b c d x y z : Col F} {i j h k l : ℕ} {m : ℕ → ℕ}


theorem Turn.pass (t : Turn R V A B P E m) (g : Open R V A) :
    Open R V B ∧ (∀ a b, Best R (Pair V A a b) P → Best R (Pair V B a b) P) ∧
    ∀ a b, (¬∃ Q ⊆ R, Pair V A a b Q) → ¬∃ Q ⊆ R, Pair V B a b Q := by
  induction E using Finset.induction_on generalizing B with
  | empty =>
    have e : B = A := funext fun i => t.same i (notMem_empty _)
    subst B
    exact ⟨g,fun _ _ => id,fun _ _ => id⟩
  | @insert i E h ih =>
    obtain ⟨C,j,d,l,p,rfl⟩ := t.split h g.sub
    obtain ⟨c,k,f⟩ := ih d
    exact ⟨⟨g.sub,l.triangle c.dag,l.alive c.live,g.first⟩,
      fun _ _ w => l.best (k _ _ w) p,fun _ _ w => l.failure (f _ _ w)⟩

theorem Turn.twin (t : Turn R V A B P E m) (s : Twin V A a b j k)
    (n : ∀ i ∈ E, B i j = 0 ∧ B i k = 0) : Twin V B a b j k := by
  refine ⟨fun i h => ?_,s.first,s.second⟩
  by_cases w : i ∈ E
  · rw [(n i w).1,(n i w).2]
  rw [t.same _ w,s.equal _ h]

end NR15.Root.Tilt
