import WLMI.ThreadBits.After
import WLMI.Delay.SpineCycle
import WLMI.ThreadBits.PopLaw

/-! # A typed decreasing iteration counter for a guarded jet -/
noncomputable section
namespace WLMI.ThreadBits
open History LV Model
open Twin (tree draw Link Joint)
variable {K X Y Z U : Type} [Field K] [DecidableEq K]
    {C : Machine K} {I : Link X X} {J : Link Y Y}
    {p : Jet K X X} {n t j a b : ℕ}

abbrev jetDomain {S : Link K K} {q : Jet K X Y} (_ : Joint S I J q q) := I
abbrev jetTarget {S : Link K K} {q : Jet K X Y} (_ : Joint S I J q q) := J

theorem JTrace.iterate (L : Laws C) (hp : Joint C.link I I p p)
    {f : X → Bool} (A : Build K f t)
    (P : ℕ → X → Prop) (x : X) (hi : P n x)
    (hs : ∀ i, i < n → ∀ y, P (i+1) y →
      C.safe j (tree A.program) (I.repr y) ∧ JTrace C j p (I.repr y) ∧
      ∀ v : p.Space, P i (Height.Flow.out p y v)) :
    JTrace C j (Jet.iterate A p n) (I.repr x) := by
  induction n generalizing x with
  | zero => exact JTrace.free rfl
  | succ n ih =>
    obtain ⟨ht,hr,ho⟩ := hs n (Nat.lt_succ_self _) x hi
    rw [Jet.iterate]
    refine JTrace.branch _ ht (JTrace.free rfl) (JTrace.link L hp hr ?_)
    intro v
    exact ih _ (ho v) (fun i h => hs i (by omega))

theorem surround {f : X → Y} {g : X × Z → U}
    (A : Build K f a) (D : Cmd K Y Z) (E : Build K g b) (x : X) :
    ((Cmd.seq (.pair (.atom .copy) (.seq A.program D)) E.program).run x).1 =
      g (x,(D.run (f x)).1) := by
  simp only [Cmd.run,addCost,(A.spec x).1,(E.spec _).1]

end WLMI.ThreadBits
end
