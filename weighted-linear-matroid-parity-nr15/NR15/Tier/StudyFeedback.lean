import NR15.Tier.StudyArrival
import NR15.Tier.Layer

/-! Fix the actual raw words once. The equality and actual observations
are paired through the very same transported test map. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Skew.Hubs
open NR53.Wedge.Recover NR15.Root.Tags

variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}

theorem read_comp {n : ℕ} (u : Fin n → Fin n → F) (z : Fin n → F) :
    (dotProductEquiv F _ z).comp (extend u) = dotProductEquiv F _ (read u z) := by
  apply (Pi.basisFun F _).ext
  intro i
  rw [Pi.basisFun_apply]
  change z ⬝ᵥ extend u (axis F i) = read u z ⬝ᵥ axis F i
  rw [dot_axis,extend_axis]
  rfl

namespace Witness
variable {b : Witness t x} {a : Mem F}

def charge (t : Stage F) (x : Digit.Frame F) (J : Selection t.pairs) :=
  ∑ i ∈ J, due t x i

namespace Endpoint
variable (e : b.Endpoint a)

structure Feedback where
  X : Selection t.pairs → Channel F (Fin b.n)
  Y : Selection t.pairs → Channel F (Fin b.n)
  L : Selection t.pairs → List (Fin b.n)
  words : ∀ J, Origin.SourceWord b.τ (tag t) J (L J)
  use : ∀ J, ∃ d, Use e.Q Set.univ J (charge t x J) d (X J) (Y J)
  full : ∀ J, (matrixForm e.d.D.form).C (X J) =
    Wedge.push (extend e.d.u) ((matrixForm b.q.base.alt).C (term F (L J)))

theorem chosen : Nonempty e.Feedback := by
  have all (J : Selection t.pairs) :=
    e.known.all.union (Y:=Set.univ) (Set.Subset.refl _) J (fun _ _ => Set.mem_univ _)
  choose w X d Y h using all
  choose L q y using fun J => e.physical (h J)
  refine ⟨⟨X,Y,L,q,fun J => ⟨d J,?_⟩,y⟩⟩
  have m := (h J).priced e.known.account.price e.known.account.dis
  rw [charge,← m.2]
  exact h J

abbrev drive := (arrival t x a).1.1
abbrev rates (i : Fin b.n) := evalAt b.n (drive (t:=t) (x:=x) (a:=a)).1.2 i
abbrev gauge := (drive (t:=t) (x:=x) (a:=a)).2.1
abbrev level (i : Fin b.n) := rates (x:=x) (b:=b) (a:=a) i - gauge (t:=t) (x:=x) (a:=a)
abbrev masked := (trimmed e.d.D (drive (t:=t) (x:=x) (a:=a)).1.2).inputRow
  (eqRow e.d.D (drive (t:=t) (x:=x) (a:=a)))

namespace Feedback
variable {e} (f : e.Feedback)
def trueCol (J : Selection t.pairs) := response (dotProductEquiv F _ (b.src a))
  ((matrixForm b.q.base.alt).C (term F (f.L J)))
def termCol (J : Selection t.pairs) := response (dotProductEquiv F _ e.d.D.c)
  ((matrixForm e.d.D.form).C (f.X J))
def shown (J : Selection t.pairs) := response (dotProductEquiv F _ e.masked.c)
  ((matrixForm e.masked.form).C (f.Y J))

theorem physical (J : Selection t.pairs) :
    f.termCol J = extend e.d.u (f.trueCol J) := by
  rw [termCol,f.full,response,LinearMap.comp_apply,cut_push,read_comp,e.source,first_push]
  rfl

theorem actual (J : Selection t.pairs) (z : Fin b.n → F) :
    Wedge.tested (matrixForm e.d.D.form) e.d.D.c z (f.X J) =
      read e.d.u z ⬝ᵥ f.trueCol J := by
  change z ⬝ᵥ f.termCol J = _
  rw [f.physical,← dotProductEquiv_apply_apply,← LinearMap.comp_apply,read_comp]
  rfl

theorem tagged (J : Selection t.pairs) :
    ∃ d, Join e.d.P Set.univ (charge t x J) d (f.X J) (f.Y J) := by
  obtain ⟨d,u⟩ := f.use J
  exact ⟨d,e.known.forgetful ▸ u.join⟩

end Feedback
end Endpoint
end Witness
end NR15.Tier.Study
