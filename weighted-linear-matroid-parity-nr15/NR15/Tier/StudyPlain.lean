import NR15.Tier.StudyRestrict
import NR15.Tier.StudyEquated
/-! Restriction of the computed greedy labels to the real pairs.
The normal, unaugmented coordinate map is sufficient for this step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness.Endpoint.Feedback
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge
open NR53.Wedge.Recover NR15.Root.Tags SignedTerminal Chart
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}
variable (f : e.Feedback)

def completeCol (J : Selection t.x.pairs) :=
  NR15.Tier.lookup F (Option.map (up (p:=t.x.pairs) (extra t.a)))
    (f.vector (unextended (extra t.a) J))

def restrictedCol (J : Selection t.x.pairs) :=
  NR15.Tier.lookup F (Report.keep b) (f.trueCol (unextended (extra t.a) J))

theorem record_axis (J : Selection t.x.pairs) (i : Axis t.x.pairs) :
    f.completeCol J (some i) = f.restrictedCol J i := rfl

theorem front_line {p h : ℕ} (B : Chart.Form F (p+h)) (c : Axis (p+h) → F)
    (J : Selection p) (v : Option (Axis (p+h)) → F)
    (u : Response F (padded (border B c) (region (unextended h J))) v) :
    Response F (padded (border (B.submatrix (up h) (up h)) (c ∘ up h)) (region J))
      (NR15.Tier.lookup F (Option.map (up h)) v) := by
  rw [← restricted] at u
  have d := padded_submatrix (border B c)
    (Option.map_injective (closed p h).inj) (region J)
  have w := d.symm.transport u
  rw [border_sub] at w
  exact w

theorem lays (J : Selection t.x.pairs) :
    Response F (padded (border b.visible (b.small a)) (region J)) (f.completeCol J) :=
  front_line (p:=t.x.pairs) (h:=extra t.a) b.B (b.src a ∘ b.legs) J _ (f.line _)

theorem support (J : Selection t.x.pairs) :
    gather F (Report.keep b) (f.restrictedCol J) = f.trueCol (unextended (extra t.a) J) := by
  refine gather_pull (b.legs.injective.comp (closed t.x.pairs (extra t.a)).inj) (f.trueCol (unextended (extra t.a) J)) ?_
  intro i ni
  obtain ⟨j,rfl⟩ := b.legs.surjective i
  have m : j.1 ∉ unextended (extra t.a) J := by
    intro u
    obtain ⟨k,rfl⟩ := in_front J (extra t.a) j u
    exact ni ⟨k,rfl⟩
  by_contra q
  let V := unextended (extra t.a) J
  have nz : f.vector V ≠ 0 := fun n => q (congrFun n (some j))
  have out : some j ∉ region V := by
    rintro (h|⟨k,v,g⟩)
    · contradiction
    cases g; exact m v
  exact q (((f.line V).line nz).kill.1 (some j) out)

theorem restricted_greedy {key : Selection t.pairs → ℤ}
    (inj : Function.Injective key)
    (h : ∀ J K, key J < key K → charge t x J ≤ charge t x K) (J : Selection t.x.pairs) :
    unextended (extra t.a) J ∈ greedy F f.shown key ↔
      J ∈ greedy F f.restrictedCol (key ∘ unextended (extra t.a)) := by
  rw [f.coincides inj h]
  apply greedy_section (NR15.Tier.lookup F (Report.keep b))
    (gather F (Report.keep b)) f.support
  intro K n
  rcases plain (p:=t.x.pairs) (h:=extra t.a) K with y|⟨i,g⟩
  · exact (n y).elim
  exact funext (fun j => congrFun (f.vanishing K i g) (some j))

end NR15.Tier.Study.Witness.Endpoint.Feedback
