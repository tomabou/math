import NR15.Tier.StudyFeedback
import NR15.Tier.RealTerm
import NR15.Tier.Submatrix
/-! The full raw response is the odd cofactor line in the original
physical columns; no dependence on a selected equality probe remains. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal
variable {F : Type} [Field F] [DecidableEq F] {p : ℕ} {t : Stage F} {x : Digit.Frame F}

def sleeve (J : Selection p) := {i : Chart.Axis p | i.1 ∈ J}

theorem cover {I : Type} (q : Chart.Axis p → I) (J : Selection p) :
    Option.map q '' region J =
      Set.range (Option.map (q ∘ (Subtype.val : ↥(sleeve J) → Chart.Axis p))) := by
  ext i
  cases i with
  | none => exact iff_of_true ⟨none,Set.mem_insert _ _,rfl⟩ ⟨none,rfl⟩
  | some i =>
    constructor
    · rintro ⟨_|b,t,e⟩
      · contradiction
      obtain h|⟨k,l,v⟩ := t
      · contradiction
      cases v
      exact ⟨some ⟨b,l⟩,e⟩
    rintro ⟨_|b,t⟩
    · contradiction
    exact ⟨some b.val,Set.mem_insert_of_mem _ ⟨b.val,b.property,rfl⟩,t⟩

namespace Witness
variable {b : Witness t x} {a : Mem F} {e : b.Endpoint a}

theorem tag_eq (i : Chart.Axis t.pairs) :
    b.τ.name (b.legs i) = tag t i.1 := by
  change b.τ.name (b.τ.place (tag t i.1,i.2)) = _
  simp [Reprice.Task.name]

namespace Endpoint.Feedback
variable (f : e.Feedback)
def scalar (J : Selection t.pairs) :=
  vac ((matrixForm b.q.base.alt).C (term F (f.L J)))
def vector (J : Selection t.pairs) := cons (f.scalar J) (f.trueCol J ∘ b.legs)

theorem axes (J : Selection t.pairs) (i : Fin b.n) :
    i ∈ f.L J ↔ i ∈ Set.range (b.legs ∘ (Subtype.val : ↥(sleeve J) → Chart.Axis t.pairs)) := by
  obtain ⟨i,rfl⟩ := b.legs.surjective i
  rw [(f.words J).2,tag_eq]
  constructor
  · rintro ⟨j,m,u⟩
    have v : i.1 = j := Sum.inl.inj u
    exact ⟨⟨i,show i.1 ∈ J from v.symm ▸ m⟩,rfl⟩
  rintro ⟨j,u⟩
  have y := b.legs.injective u
  exact ⟨j.val.1,j.property,congrArg (fun j => tag t j.1) y.symm⟩

theorem line (J : Selection t.pairs) :
    Response F (padded (border b.B (b.src a ∘ b.legs)) (region J)) (f.vector J) := by
  have r := real_term b.q.base.alt (b.src a) (f.words J).1 (f.axes J)
  rw [← cover b.legs J] at r
  have h := padded_submatrix (border b.A (b.src a)) (Option.map_injective b.legs.injective) (region J)
  have g := h.symm.transport r
  rw [border_sub] at g
  convert g using 1
  funext i
  cases i <;> rfl

end Endpoint.Feedback
end Witness
end NR15.Tier.Study
