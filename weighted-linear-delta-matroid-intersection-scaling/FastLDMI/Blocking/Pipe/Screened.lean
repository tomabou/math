import FastLDMI.Blocking.Pipe.ChitBudget

/-! The prefix gate between the two processes. Every actually passed split belongs to the true paid set; on losses every split is passed. -/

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

variable {X : Type} {a₁ a₂ a₃ a₄ : X}
namespace Memo

variable {b₀ b₁ b₂ : Memo X I K}

variable {ord : I → X} {plan : Plan I K} {ans : Option (Plan I K)}

variable [LinearOrder X] {d : Arms.Dag.Order X} {e : X} {Z : Finset X}
    {tag : Option X}

variable {Y : Type} {okay : Y → Prop} {step : Deck.Child X Y I K}
    {y₀ y₁ : Y} {μ ν : List X} {c₀ c₁ c₂ : ℕ}

variable {c : Machine I X} {s₀ s₁ s₂ s₃ : Tape X I K Y}
    {q₀ q₁ : Reply I K} {tr : Lane.Tree I}

variable {p₀ p₁ p₂ : Notice X I K Y}

variable [DecidableEq K] {j₀ j₁ j₂ : Job I X K} {t₀ t₁ t₂ : Lane.Tree I}
variable {q : Argument I X K}

variable {j : Packet I X K} {z₀ z₁ : X → X}
    {sl : Lane I K} {tree : Lane.Tree I}

open Spool
namespace Conveyor
omit [Fintype I]

variable {sz sz₁ sz₂ : List (Chit I X K)} {hit : Bool}

structure Screened (tree : Lane.Tree I) (sz : List (Chit I X K)) (hit : Bool)
    (R : Finset I) : Prop where
  prior : sz <+: word X K tree
  paid : (heads sz).toFinset ⊆ R
  whole : hit = false → sz = word X K tree

theorem Screened.bound (v : Screened tree sz hit R)
    (g : (tree.visited.image φ).card = tree.splits) :
    sz.length ≤ part tree R ∧ demands (toll φ) sz ⊆ (visible tree R).image φ := by
  have y := heads_prefix v.prior
  have c : (heads (word X K tree)).toFinset.card = (heads (word X K tree)).length := by
    rw [heads_count,heads_visited]
    exact le_antisymm (all_splits _) (g ▸ card_image_le)
  have d : (heads (word X K tree)).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m:=(heads (word X K tree) : Multiset I))).mp c
  have n := y.nodup d
  have u : (heads sz).toFinset ⊆ visible tree R := by
    refine subset_inter ?_ v.paid
    rw [←heads_visited (X:=X) (K:=K)]
    exact fun i m => List.mem_toFinset.mpr (y.subset (List.mem_toFinset.mp m))
  rw [heads_toll]
  refine ⟨?_,image_mono _ u⟩
  have w := card_le_card u
  rw [List.toFinset_card_of_nodup n] at w
  have := heads_length v.prior
  unfold part
  omega

theorem Screened.all (tree : Lane.Tree I) (h : tree.visited ⊆ R) :
    Screened tree (word X K tree) false R :=
  ⟨List.prefix_refl _,by rw [heads_visited];exact h,fun _ => rfl⟩

theorem Screened.skipped (tree : Lane.Tree I) :
    Screened (X:=X) (K:=K) tree [] true R :=
  ⟨by simp,by simp,by simp⟩

theorem Screened.extend (h : Screened tree sz hit R) (d : R ⊆ W) :
    Screened tree sz hit W := ⟨h.prior,h.paid.trans d,h.whole⟩

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
