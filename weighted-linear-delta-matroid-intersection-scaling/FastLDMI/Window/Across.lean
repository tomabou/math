import FastLDMI.Window.Ceiling

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K} {P : Finset V}
  {i j : V} {φ : K →+* F} {u v : V → F}

namespace Settled
variable (a : Settled M s P)
include a

def across (a : Settled M s P) (φ : K →+* F) :=
  φ.mapMatrix D.B - a.frame.inside (φ.mapMatrix D.B)

theorem across_alt (φ : K →+* F) : Alt (a.across φ) := by
  have g : Alt (φ.mapMatrix D.B) := by
    constructor
    · intro i; exact (congrArg φ (a.valid.facts.prop.alt.diag i)).trans (map_zero φ)
    · intro i j; exact (congrArg φ (a.valid.facts.prop.alt.skew i j)).trans (map_neg φ _)
  refine alt_of_quad fun x => ?_
  rw [across,sub_mulVec,dotProduct_sub,alternating g,
    alternating (a.frame.inside_alt g),sub_zero]

theorem cell (φ : K →+* F) (p : i ∈ P) (q : j ∈ P) :
    a.across φ i j = a.valid.across φ i j := by
  simp only [across,State.Valid.across,sub_apply,Frame.inside,Matrix.of_apply,a.same p,q,
    true_and,a.mode p]
  rfl

theorem row (φ : K →+* F) (n : 0 < s.stamp i) (q : j ∈ P) :
    (a.across φ *ᵥ lift φ (s.vector i)) j =
    (a.valid.across φ *ᵥ lift φ (s.vector i)) j := by
  change (a.across φ j) ⬝ᵥ _ = (a.valid.across φ j) ⬝ᵥ _
  rw [State.lift_vector_dot,State.lift_vector_dot,
    a.cell _ q (a.lead _ n),a.cell _ q (a.side _ n)]

theorem cross_col (n : 0 < s.stamp i) : s.Silent φ (a.across φ *ᵥ lift φ (s.vector i)) := by
  intro j m
  have e := a.valid.cross_col (φ := φ) n j m
  rw [State.lift_vector_dot,a.row _ n (a.lead _ m),a.row _ n (a.side _ m),
    ← State.lift_vector_dot]
  exact e

theorem off_col (p : j ∈ P) (g : s.mode j = .off) :
    s.Silent φ (a.across φ *ᵥ unitVec F j) := by
  intro i n
  have d : s.tag i ≠ s.tag j :=
    fun e => (a.valid.eligible n).active ((State.has_tag e).1.trans g)
  rw [dotProduct_comm,alternate (a.across_alt _),unit_dot,a.row _ n p,
    a.valid.across_out n d,a.off p g (b := some i) n,map_zero,neg_zero]

theorem cross (φ : K →+* F) (v : V → F)
    (o : a.frame.Out (lift φ (spare P (s.label D))) v) :
    a.frame.In (lift φ (spare P (s.label D))) (a.across φ *ᵥ v) := by
  apply a.incoming
  · intro i n
    rw [dotProduct_comm,alternate (a.across_alt φ),dotProduct_comm v,
      a.kills (a.cross_col n) o,neg_zero]
  · intro i p g
    rw [← unit_dot i (a.across φ *ᵥ v),alternate (a.across_alt φ),dotProduct_comm v,
      a.kills (a.off_col p g) o,neg_zero]

end Settled

end
end FastLDMI.Gliding
