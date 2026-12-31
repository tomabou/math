import NR53.SwitchGuide
import NR53.Clusters

/-! A group with no row can be encoded by a single ordinary column pair. No extra selector rows are needed for any such group. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I J H U : Type} [Field F] [Fintype I] {A : Matrix I I F}
  {c z : I → F} {i j : I}

namespace Hubs
variable [DecidableEq I] {D : Family F I U} {R : Hubs D H} {T S : Finset U}
  {a k : H}

variable {γ : I → Bool}
def Slim (R : Hubs D H) (γ : I → Bool) :=
  ∀ k : H, (∀ i, R.ofAxis i = k → γ i = false) →
    ∃ u v : I, ∀ i, R.ofAxis i = k → i = u ∨ i = v

theorem slim_binary (h : Function.Injective R.tag) (γ : I → Bool) : Slim R γ := by
  intro k _
  obtain ⟨u,e⟩ := R.exists_tip k
  refine ⟨R.hub k,R.tip u,fun i a => ?_⟩
  rcases R.cover i with d|⟨v,rfl⟩
  · exact .inl (d.trans (congrArg R.hub a))
  · exact .inr (congrArg R.tip (h (a.trans e.symm)))

theorem Slim.pair (h : Slim R γ) (v : ∀ i, R.ofAxis i = k → γ i = false) :
    ∃ u : I, R.ofAxis u = k ∧ u ≠ R.hub k ∧
      ∀ i, R.ofAxis i = k → i ≠ R.hub k → i = u := by
  obtain ⟨m,e⟩ := R.exists_tip k
  have a : R.tip m ≠ R.hub k := e ▸ R.diff m
  obtain ⟨i,j,t⟩ := h k v
  refine ⟨R.tip m,e,a,fun l d f => ?_⟩
  rcases t (R.hub k) (R.own _) with x|x <;> rcases t (R.tip m) e with y|y <;>
    rcases t l d with z|z <;> grind

variable [Fintype U] {E : R.Resolution}

theorem Slim.next (h : Slim R γ) (g : Guide E) (a : Graded D.B γ Bool.not)
    {B : Matrix I I F} (c : I → F) (b : Alt B) :
    Slim (g.clusters B c b) γ := by
  intro t v
  have e (i : I) : g.toHead i = t ↔ E.together (R.ofAxis t.val) (R.ofAxis i) := by
    rw [← g.group]
    apply Iff.trans (show g.toHead i = t ↔ g.stage.pin t.val = g.stage.pin i from by
      rw [t.property]
      exact ⟨fun e => (congrArg Subtype.val e).symm,fun p => Subtype.ext p.symm⟩)
    exact g.joined
  have p (i : I) (m : g.toHead i = t) : R.ofAxis i = R.ofAxis t.val := by
    by_contra y
    have l := (e i).mp m
    have f : E.full (R.ofAxis t.val) := by_contra fun u => y (E.singleton l u).symm
    obtain ⟨q,o,r⟩ := Resolution.has_row f a l (Ne.symm y)
    exact Bool.false_ne_true ((v q ((e q).mpr o)).symm.trans r)
  obtain ⟨u,w,r⟩ := h (R.ofAxis t.val)
    (fun i m => v i ((e i).mpr (by rw [m];exact E.eqv.refl _)))
  exact ⟨u,w,fun i m => r i (p i m)⟩

end Hubs

end NR53.Skew
