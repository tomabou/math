import FastLDMI.Blocking.Pipe.ReceiptClose

/-! Restoration of suppressed coordinates does not alter a successful reconstruction plan. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {φ ψ : I → I}

variable {J : Finset I} {o : Arms.Dag.Order I}

variable {r₀ r₁ r₂ : Reply I K} {π₀ : Plan I K}

def unmask (U : Finset I) : Reply I K → Reply I K
  | .loss W => .loss (U ∪ W)
  | .win p => .win p

theorem Correct.unmask (h : Guide A S L) (p : Correct A S L z y R r₀)
    (v : Bound A S L U y y) (m : Signal L y)
    (t : ∀ i ∈ L \ U, z i = x i) :
    Correct A S L x y R (Pipe.unmask U r₀) := by
  cases r₀ with
  | loss W =>
    have n := (v.join h p.2.swap m).swap
    exact ⟨p.1.trans subset_union_right,n.alter
      (fun _ a => t _ (sdiff_subset_sdiff Subset.rfl subset_union_left a))⟩
  | win π =>
    obtain ⟨_,d,e,_⟩ := v
    exact ((Won.mask h d e t (Won.swap p)).swap).down subset_union_left

theorem Correct.unerase (h : Guide A S L) (p : Correct A S L (erase U x) y R r₀)
    (v : Bound A S L V y y) (m : Signal L y) (t : U ⊆ V) :
    Correct A S L x y R (Pipe.unmask V r₀) :=
  p.unmask h v m (fun _ a => if_neg (fun k => (mem_sdiff.mp a).2 (t k)))

theorem Correct.rotate [DecidableEq K] (p : Correct A S L (Lane.pivoting x y k)
    (later (Lane.pivoting x y k) (Lane.waiting x y k) k) R r₀) :
    Correct A S L x y R r₀ := by
  have u : Correct A S L (Lane.pivoting x y k) (Lane.waiting x y k) R r₀ :=
    Correct.diff p
  unfold Lane.pivoting Lane.waiting at u
  split at u
  · exact u
  exact u.swap

end
end FastLDMI.Blocking.Route.Pipe
