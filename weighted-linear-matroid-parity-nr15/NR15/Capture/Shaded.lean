import NR15.Capture.Outputs
import NR15.Capture.Commute
import NR15.Capture.History
import NR15.Capture.Support
import NR53.InitLabPeriodNormalize
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Capture


open NR53 Matrix Finset Module Skew NR53.Branched
open NR53.Wedge NR53.Wedge.Spin
open scoped Classical symmDiff
variable {F : Type} [Field F] {r p n m : ℕ}
  {A : Mat F r p} {J V K : Selection p} {S T : Selection r}
  {a : Layout p S n} {b : Layout p T m}
  {D : Chart.Marks F}
  {u v : Ext F (Fin n → F) →ₗ[F] F}
  {x y : Ext F (Fin n → F)} {B : Wedge.Form F (Fin n → F)}
  {z w : Fin n → F} {i j : Fin n} {L : Set (Fin n)}
local notation "Vec" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {X : Matrix (Fin n) (Fin n) F} {G : Wedge.Form F (Fin n → F)}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : (Fin n → F) →ₗ[F] (Fin n → F)} {q : Fin n → F × F}
  {v₀ : Branched.Addr} {l₀ : Ordinary.Answer} {w₀ : Chart.MixTable F}


open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR53.Repair.Actual
open NR53.Branched.Rescan.Period

variable [DecidableEq F]

theorem Saved.shift (c : Saved A J a (reads B E) D)
    (w : WithinAxes E L) (g : Remote E L)
    (h : ∀ i ∈ L, X i = axis F i) (r₀ : ∀ i ∈ L, ∀ j ∉ L, X j i = 0)
    (eq : physical G = Repair.transport X (physical B)) (ok : IsUnit X)
    (leg : ∀ i, X (a.leg i) = Gauge.byPair a.peer (fun j => (w₀ j.val).2) (a.leg i))
    (un : ∀ i, X (a.unit i) = axis F (a.unit i))
    (r : Branched.Names a v₀) (m₀ : Masks l₀ J S) :
    Saved A J a (reads G E) (Chart.adjusted p v₀ l₀.1 w₀ D) := by
  apply c.mix (v:=reads G E) (w₀:=w₀) ok _ (alter w g h r₀ eq) r m₀
  exact ⟨leg,un⟩

variable {Y : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {t : Upper (Fin n)} {ρ : Fin n → Fin n} {π τ χ : Fin n → ℤ} {Q : FamilyOut F (Fin n)}

theorem Saved.trim (k : Saved A J a (reads (forestForm G Y) E) D)
    (s : Upper.Build true t ρ π τ χ Q Y) (h : WithinAxes E t.hidden)
    (d : t.zone ⊆ L) (r : axes a ⊆ L) :
    Saved A J a (reads (forestForm (Nested.shut L G) Y) E) D := by
  apply k.support
  intro x g
  exact (shut_value s d (E x) (h (t.hidden_subset.trans d) (mono g r))).symm

end NR15.Capture
