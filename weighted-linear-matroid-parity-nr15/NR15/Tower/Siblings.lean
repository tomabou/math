import NR15.Tower.Line

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tower

open NR53 NR53.Front Skew Skew.Hubs Wedge Spin Phys Reader Collect
open NR15.Ridge NR15.Crown
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m w r e o t u : ℕ}
  {i j x : Fin n} {a b : Fin n → Fin n} {h : Fin n → Pile F}
  {p s π : Fin n → ℤ} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {T : Fin n → FamilyOut F (Fin n)}
  {b₀ b₁ b₂ b₃ : Replace.Packet F} {z : Roll.Layer F}
  {c : Deck F n} {κ : Archive F (Fin n)} {f : ℕ → ℕ}


theorem Route.expand (q : Route κ c π i l r f) (v : r ≤ u)
    (s₀ : ∀ k, r ≤ k → k < u → ¬ κ.zone k i) : Route κ c π i l u f := by
  refine ⟨fun d h => ⟨(q.stamp d h).1,(q.stamp d h).2.1.trans_le v,(q.stamp d h).2.2⟩,?_⟩
  intro d h
  cases d with
  | succ d => exact q.gap _ h
  | zero =>
    have e := q.gap 0 h
    simp only [ite_true] at e ⊢
    exact ⟨e.1.trans_le v,fun k a b => if y : r ≤ k then s₀ k y b else
      e.2 k a (by omega)⟩

theorem Route.start (q : Route κ c π i l r f) (v : u ≤ l) : Route κ c π i u r f :=
  ⟨fun d h => ⟨v.trans (q.stamp d h).1,(q.stamp d h).2⟩,q.gap⟩

theorem Marked.merge (v : Marked κ c π L l m) (y : Marked κ c π S m r)
    (d : Disjoint L S) : Marked κ c π (L ∪ S) l r := by
  refine ⟨v.le.trans y.le,?_,?_⟩
  · rintro i (e|e)
    · obtain ⟨f,g⟩ := v.line i e
      exact ⟨f,g.expand y.le (fun k a b w => Set.disjoint_left.mp d e (y.out k a b i w))⟩
    obtain ⟨f,g⟩ := y.line i e
    exact ⟨f,g.start v.le⟩
  intro k a b i w
  rcases lt_or_ge k m with h|h
  · exact Or.inl (v.out _ a h i w)
  exact Or.inr (y.out _ h b i w)

theorem Marked.empty (v : ∀ i ∈ L, high c i = 0) : Marked κ c π L l l := by
  refine ⟨le_rfl,fun i h => ⟨fun _ => 0,?_⟩,fun _ u v => ((not_lt_of_ge u) v).elim⟩
  constructor <;> intro k e <;> rw [v i h] at e <;> omega

theorem parts (a : Fin n → Fin n) (v : j ∈ S) :
    a ⁻¹' S = part a j ∪ a ⁻¹' (S \ {j}) ∧ Disjoint (part a j) (a ⁻¹' (S \ {j})) := by
  constructor
  · ext i
    by_cases k : a i = j <;> simp [part,k,v]
  exact Set.disjoint_left.mpr (fun i x y => y.2 x)


end NR15.Tower
