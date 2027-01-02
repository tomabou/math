import NR15.Root.MdSoundStack
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Finset
open NR15.Tier.Track

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
  {Γ : V → Upper (Fin n)} {c d : Upper (Fin n)}
  {gate : Set (Fin n) → Prop} {Λ Δ Ξ J L : Set (Fin n)}

def stepped (Γ : V → Upper (Fin n)) (gate : Set (Fin n) → Prop) (L : Set (Fin n)) :=
  Below Γ L ∧ (gate L ∨ ∃ g, L ⊆ (Γ g).zone)

theorem stepped_down (h : ∀ L U, L ⊆ U → gate U → gate L)
    (a : J ⊆ L) (v : stepped Γ gate L) : stepped Γ gate J := by
  refine ⟨fun g y => v.1 g (y.trans a),?_⟩
  rcases v.2 with x|⟨g,u⟩
  · exact .inl (h _ _ a x)
  exact .inr ⟨g,a.trans u⟩

theorem continue_guard (u : gate ∅)
    (x : ∀ i, i ∈ c.hidden ↔ ∃ g, i ∈ (Γ g).zone)
    (a : Disjoint Λ c.hidden) (b : Δ ⊆ c.hidden) :
    Guards Γ gate (stepped Γ gate) Λ Δ (Λ ∪ Δ) := by
  refine ⟨fun _ e => e.1,?_,?_⟩
  · intro L h m
    have t (i) (q : i ∈ L) : i ∉ c.hidden := by
      intro v
      obtain ⟨j,w⟩ := (x _).mp v
      exact m i q j w
    refine ⟨?_,fun i q => ⟨.inl,fun v => v.resolve_right (fun y => t i q (b y))⟩⟩
    rcases h.2 with v|⟨j,v⟩
    · exact v
    have : L = ∅ := Set.eq_empty_of_forall_notMem (fun i q => m i q j (v q))
    rwa [this]
  intro g L sub _ i w
  exact ⟨.inr,fun v => v.resolve_left (fun y =>
    Set.disjoint_left.mp a y ((x _).mpr ⟨g,sub w⟩))⟩

end NR53.Wedge.Spin.Deferred.Nested
