import NR15.Tier.StudyAux
import NR15.Tier.StudyLine
/-! Any output using a private pair projects to zero on all
ordinary coordinates, including the scalar input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal Chart
variable {F : Type} [Field F] {p h r : ℕ}
  {Y : Mat F (r+h+h) (p+h)} {J : Selection p}
  {B : Chart.Form F (p+h)} {U : Change F (p+h)} {d : Axis (p+h) → F}
  {K : Selection (p+h)} {v : Option (Axis (p+h)) → F}

theorem near_ne_far (i : Fin p) (j : Fin h) : Fin.castAdd h i ≠ Fin.natAdd p j := by
  intro e
  have m : i.val = p + j.val := congrArg Fin.val e
  omega

theorem silent (n : Neat Y)
    (q : Represents (rewriteMat Y U) (withExtra J h) B)
    (a : Alt B) (i : Fin h)
    (l : ∀ k, d (Fin.natAdd p i,k) = 0)
    (m : Fin.natAdd p i ∈ K)
    (u : Response F (padded (border B d) (region K)) v) :
    NR15.Tier.lookup F (Option.map (up (p:=p) h)) v = 0 := by
  obtain ⟨w,o,z,s⟩ := isolated n q a i
  have c : d ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    rintro ⟨j,k⟩ _
    apply mul_eq_zero.mpr
    by_cases t : w (j,k) = 0
    · exact .inr t
    have g : j = Fin.natAdd p i := s _ t
    exact .inl (g.symm ▸ l k)
  refine u.vanish _ (z:=cons 0 w) (fun y => o (cons_eq_zero.mp y).2) ?_ ?_
  · refine ⟨?_,?_⟩
    · rintro (_|j) e
      · rfl
      change w j = 0
      by_contra b
      exact e (Set.mem_insert_of_mem _ ⟨j,show j.1 ∈ K from (s _ b).symm ▸ m,rfl⟩)
    intro j _
    rw [Skew.action,z,c,zero_smul,sub_zero,cons_zero]
    rfl
  funext j
  cases j with
  | none => rfl
  | some j =>
    change w (up h j) = 0
    exact not_ne_iff.mp (fun b => near_ne_far j.1 i (s _ b))

variable [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}

namespace Witness.Endpoint.Feedback
variable (f : e.Feedback)

theorem vanishing (K : Selection t.pairs) (i : Fin (extra t.a))
    (h : Fin.natAdd t.x.pairs i ∈ K) :
    NR15.Tier.lookup F (Option.map (up (p:=t.x.pairs) (extra t.a))) (f.vector K) = 0 := by
  obtain ⟨U,_,q⟩ := b.represented
  rw [b.decoded.2] at q
  exact silent t.compact.neat q b.alt i (b.extra_zero a i) h (f.line K)

end Witness.Endpoint.Feedback
end NR15.Tier.Study
