import NR15.Root.LexScript
import NR15.Root.Process
/-! An unsaturated flag is a list of disjoint saturated pieces.
For the suffix, record the best successful continuation of
each coordinate, including the direct end at the source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

def Ends (K : Matrix I I F) (h : I → I) (T : Finset I)
    (f : I → F) (i : I) (Y : Finset I) :=
  (Y = ∅ ∧ f i ≠ 0) ∨ Won (Realizes K h T f) (K i) Y

def Probe (K : Matrix I I F) (h : I → I) (T : Finset I)
    (f : I → F) (ρ ι : I → ℕ) (i : I) : Option (Finset I) → Prop
  | none => ∀ Y, ¬Ends K h T f i Y
  | some Y => Ends K h T f i Y ∧
      ∀ Z, Higher h ρ ι Y Z → Ends K h T f i Z → Z = Y

theorem Ends.sub (g : Ends K h T f i Y) : Y ⊆ T := by
  rcases g with ⟨rfl,_⟩|g
  · exact Finset.empty_subset _
  exact g.hit.1.1

theorem no_empty (h : I → I) (ρ ι : I → ℕ) (n : S.Nonempty) :
    ¬Higher h ρ ι S ∅ := by
  obtain ⟨i,q⟩ := n
  intro w
  simpa using w _ q

theorem transfer {p : Option (Finset I)} (u : Aligned T ι κ)
    (a : Probe K h T f ρ ι i p) : Probe K h T f ρ κ i p := by
  cases p with
  | none => exact a
  | some Y =>
    rw [Probe] at a
    exact ⟨a.1,fun Z b z => a.2 _ (u.higher a.1.sub z.sub b) z⟩

theorem probe_first (g : Highest h ρ ι (Realizes K h T f) A)
    (q : A = B ++ v :: C) (l : Lost (K i) B) (m : K i ⬝ᵥ v.1 ≠ 0) :
    Probe K h T f ρ ι i (some v.2) := by
  have e := g.ordered.found _ _ _ q _ l m
  refine ⟨.inr e,?_⟩
  rintro Z p (⟨rfl,_⟩|z)
  · exact False.elim (no_empty h ρ ι e.hit.1.2.2 p)
  exact g.forward _ _ _ q _ l m _ p z

theorem probe_last (g : Highest h ρ ι (Realizes K h T f) A)
    (l : Lost (K i) A) : Probe K h T f ρ ι i (if f i = 0 then none else some ∅) := by
  split
  next t =>
    intro Y q
    exact q.elim (fun y => y.2 t) (g.ordered.skip _ l _)
  next t =>
    exact ⟨.inl ⟨rfl,t⟩,fun _ _ h => h.elim And.left fun a => (g.ordered.skip _ l _ a).elim⟩

end NR15.Tier.OA
