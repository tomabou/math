import NR15.Tier.StudyReal
import NR15.Tier.StudyBound
/-! End-to-end mathematical interface to the common order.
For the numerical terminal it remains to enumerate the equality
responses and unpack the selected labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR15.Trace SignedTerminal Chart
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F]

def Admissible (t : SignedTerminal.Test F) (S : Set t.options) :=
  ∃ (key : t.options → ℤ) (T : t.options → t.vectors),
    Exterior.Price key ∧
    (∀ V U, key V < key U → cost t.w (t.J ∆ V) ≤ cost t.w (t.J ∆ U)) ∧
    (∀ V, Response F (t.check V) (T V)) ∧ S = greedy F T key

theorem Admissible.small {t : SignedTerminal.Test F} {S : Set t.options}
    (s : Admissible t S) {K : t.options} (u : K ∈ S) : K.card ≤ 2*t.x.rows+2 := by
  obtain ⟨_,_,_,_,m,rfl⟩ := s
  exact short_label (t:=t) (m K) (greedy_nonzero u)

theorem Admissible.correct {t : SignedTerminal.Test F} {S : Set t.options}
    (s : Admissible t S) {y : SignedTerminal.Output}
    (g : ∀ i : Fin y.1, (y.2 i.val).1 = (labels t.x.pairs y i).card)
    (n : Function.Injective (labels t.x.pairs y))
    (h : Set.range (labels t.x.pairs y) = S) :
    t.Correct y := by
  subst S
  exact ⟨fun i => (g i).trans_le (s.small ⟨i,rfl⟩),n,s⟩

namespace Record
variable {σ : ℝ} {s : Passes F σ} (u : Record s) (j : SignedTerminal.Job F)
  {b : Witness (node s j) (u.rotated j)}
  {e : b.Endpoint (u.query j)} (y : e.Feedback)

def survivors (key : Selection (node s j).pairs → ℤ) :
    Set (Selection j.t.x.pairs) :=
  insert ∅ ((unextended (extra (node s j).a)) ⁻¹' greedy F y.shown key)

theorem terminal {key : Selection (node s j).pairs → ℤ} (v : Exterior.Price key)
    (w : ∀ K L, key K < key L →
       Witness.charge (node s j) (u.rotated j) K ≤ Witness.charge (node s j) (u.rotated j) L) :
    Admissible (j.test s) (u.survivors j y key) := by
  obtain ⟨V,r,m⟩ := u.tested j (count j) b
  obtain ⟨T,h,g⟩ := copy_test j.C b.visible V (f j) (b.small (u.query j)) y.completeCol r m y.lays
  let c := unextended (p:=j.t.x.pairs) (extra (node s j).a)
  have k : Exterior.Price (key ∘ c) := restrict_order (p:=j.t.x.pairs) (h:=extra (node s j).a) v
  refine ⟨key ∘ c,T,k,?_,h,?_⟩
  · intro K L q
    have a := w (c K) (c L) q
    have low := (u.projected j b K).symm.trans_le (a.trans_eq (u.projected j b L))
    exact (sub_le_sub_iff_right _).mp (le_of_mul_le_mul_left low (by decide : (0:ℤ) < 2))
  exact (y.restore v.strict w).symm.trans (g _).symm

end Record
end NR15.Tier.Study
