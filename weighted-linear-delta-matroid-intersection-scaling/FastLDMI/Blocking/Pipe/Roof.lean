import FastLDMI.Blocking.Pipe.Rejoin

/-! A height restriction is stated on both original, unscreened endpoints. This remains true if replay substitutes a prefix proxy before suppressing a class. -/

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
omit [Fintype I]

def Prior (H : Finset I) (x : I → K) (i : I) :=
  ∀ j ∈ H, x j ≠ 0 → j < i

def Roof (L H : Finset I) (x y : I → K) (R : Finset I) :=
  R ⊆ L ∧ ∀ i ∈ H, Prior H x i → Prior H y i → Arms.Dag.Top R i

theorem Prior.blank (b : Blank H x) : Prior H x i :=
  fun j m t => (t (b _ m)).elim

theorem Prior.column (h : Tri A) (e : j ≤ i) : Prior H (A j) i :=
  fun k _ t => lt_of_not_ge fun q => t (h _ _ (e.trans q))

theorem Prior.mask (a : Prior H x i) : Prior H (erase U x) i := by
  intro j m q
  exact a _ m (fun e => q (by simp [erase,e]))

theorem Prior.top (a : Prior H x i) (b : Prior H y i)
    (s : Split H x y k) : k < i :=
  s.last.2.1.elim (a _ s.last.1) (b _ s.last.1)

theorem Prior.lower (h : Last H (offer x) (offer y) i) (q : y i = 0) :
    Prior H y i := by
  intro j m n
  exact lt_of_le_of_ne (h.2.2 _ m (.inr n)) (fun z => n (z.symm ▸ q))

theorem Roof.swap (p : Roof L H x y R) : Roof L H y x R :=
  ⟨p.1,fun _ m n e => p.2 _ m e n⟩

theorem Roof.change (p : Roof L H x y R)
    (u : ∀ i ∈ H, Prior H z i → Prior H w i → Prior H x i)
    (v : ∀ i ∈ H, Prior H z i → Prior H w i → Prior H y i) :
    Roof L H z w R :=
  ⟨p.1,fun _ m n e => p.2 _ m (u _ m n e) (v _ m n e)⟩

theorem Roof.empty : Roof L H x y ∅ :=
  ⟨empty_subset _,fun _ _ _ _ _ t => (notMem_empty _ t).elim⟩

end
end FastLDMI.Blocking.Route.Pipe
