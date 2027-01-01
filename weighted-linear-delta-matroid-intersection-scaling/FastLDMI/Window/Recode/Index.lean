import FastLDMI.Window.Ruler.Low

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Recode
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry

variable {V U E K : Type} [Fintype V] [Fintype U] [Fintype E]
  [DecidableEq V] [DecidableEq U] [DecidableEq E] [Field K]
  {C : V → Prop} {D : U → Prop} {e : U → V} {g : V → U} {j : E → U}
  {P : Input V K} {Q : Input U K} {L M R J : Matrix V V K} {h i : V}
  {f : V → K} {q : V → ℤ} {l : ℤ} {b : Bed V K} {x : Store V K}
  {a : V → Twig V K} {t : Twig V K} {n : ℕ}

/-- A change of index type. Only values actually read through a store
are constrained. The maps may be totalized arbitrarily elsewhere. -/
structure Index (C : V → Prop) (D : U → Prop) (P : Input V K) (Q : Input U K)
    (e : U → V) (g : V → U) : Prop where
  here : ∀ i, D i → C (e i)
  there : ∀ i, C i → D (g i)
  left : ∀ i, C i → e (g i) = i
  right : ∀ i, D i → g (e i) = i
  whole : ∀ i, C i → C (P.mate i)
  mate : ∀ i, D i → Q.mate i = g (P.mate (e i))
  pay : ∀ i, D i → Q.pay i = P.pay (e i)
  mat : ∀ i j, D i → D j → Q.mat i j = P.mat (e i) (e j)

def bed (e : U → V) (g : V → U) (b : Bed V K) : Bed U K :=
  ⟨g ∘ b.m ∘ e,b.q ∘ e,b.B.submatrix e e⟩

/-- Reinterpreting array indices on the active domain. Recursion here
describes the view obtained after any number of child dereferences.
The operation does not traverse the tree or copy an array. -/
def twig (e : U → V) (g : V → U) : Twig V K → Twig U K
  | .point => .point
  | .pair R J => .pair (R.submatrix e e) (J.submatrix e e)
  | .fork l f b a => .fork l (f ∘ e) (bed e g b) (fun i => twig e g (a (e i)))

def view (e : U → V) (g : V → U) (x : Store V K) : Store U K :=
  ⟨bed e g x.toBed,fun i => twig e g (x.nodes (e i))⟩

namespace Index
variable (r : Index C D P Q e g)
include r

theorem injective {i j} (a : C i) (b : C j) : g i = g j ↔ i = j :=
  ⟨fun z => by rw [←r.left i a,z,r.left j b],congrArg _⟩

theorem other {i j} (a : D i) (b : D j) : e i = e j ↔ i = j :=
  ⟨fun z => by rw [←r.right i a,z,r.right j b],congrArg _⟩

theorem partner {i} (a : C i) : Q.mate (g i) = g (P.mate i) := by
  rw [r.mate _ (r.there _ a),r.left _ a]

theorem span (s : Arbor.Span D j) : Arbor.Span C (e ∘ j) := by
  refine ⟨fun i k z => s.inj ((r.other (s.mem i) (s.mem k)).mp z),
    fun i => r.here _ (s.mem i),?_⟩
  intro i w
  obtain ⟨k,b⟩ := s.fill _ (r.there _ w)
  exact ⟨k,by rw [Function.comp_apply,b,r.left _ w]⟩

theorem area (s : Arbor.Span D j) :
    Q.mat.submatrix j j = P.mat.submatrix (e ∘ j) (e ∘ j) :=
  Matrix.ext fun i k => r.mat _ _ (s.mem i) (s.mem k)

theorem paired (s : Arbor.Span D j) : Q.paired j = P.paired (e ∘ j) := by
  have h (i k : E) : j k = Q.mate (j i) ↔ e (j k) = P.mate (e (j i)) := by
    rw [r.mate _ (s.mem i),←r.injective (r.here _ (s.mem k))
      (r.whole _ (r.here _ (s.mem i))),r.right _ (s.mem k)]
  funext S
  simp only [Input.paired,Function.comp_apply,h]

theorem tile (s : Arbor.Span D j) (q : V → ℤ) (L : Matrix V V K) :
    Q.tile j (q ∘ e) (L.submatrix e e) = P.tile (e ∘ j) q L := by
  rw [Input.tile,Input.tile,r.paired s,
    show Q.pay ∘ j = P.pay ∘ (e ∘ j) from funext fun i => r.pay _ (s.mem i),
    Matrix.submatrix_submatrix,r.area s]
  rfl

end Index

end Recode

end
end FastLDMI.Gliding
