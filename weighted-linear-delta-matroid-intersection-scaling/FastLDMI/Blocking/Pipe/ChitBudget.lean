import FastLDMI.Blocking.Pipe.PrintTree

/-! The number of tags consumed before an early return is controlled by the visible split rows. In particular, a bypass on a winning path need not expose any of the skipped subtree. -/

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

def heads (zs : List (Chit I X K)) := zs.filterMap (toll id)

@[simp] theorem heads_nil : heads (I:=I) (K:=K) (X:=X) [] = [] := rfl

@[simp] theorem heads_append (zs vs : List (Chit I X K)) :
    heads (zs++vs) = heads zs ++ heads vs := by simp [heads]

@[simp] theorem heads_fork (k : I) (zs : List (Chit I X K)) :
    heads (.fork k::zs) = k :: heads zs := rfl

theorem heads_count : (heads (word X K tree)).length = tree.splits := by
  induction tree with
  | leaf => rfl
  | fork _ _ _ l r =>
    simp only [word,heads_fork,heads_append,List.length_cons,List.length_append,l,r,Lane.Tree.splits]
    omega

theorem heads_visited : (heads (word X K tree)).toFinset = tree.visited := by
  simpa only [id_eq,image_id] using (word_toll (tree:=tree) (X:=X) (K:=K) (φ:=id))

theorem heads_toll {zs : List (Chit I X K)} :
    demands (toll φ) zs = (heads zs).toFinset.image φ := by
  induction zs with
  | nil => simp
  | cons d zs ih =>
    cases d <;> simp_all [heads,demands,toll]

theorem heads_prefix {zs : List (Chit I X K)} (h : zs <+: word X K tree) :
    heads zs <+: heads (word X K tree) := by
  obtain ⟨vs,q⟩ := h
  exact ⟨_,(heads_append zs vs).symm.trans (congrArg heads q)⟩

theorem heads_length {zs : List (Chit I X K)} (h : zs <+: word X K tree) :
    zs.length ≤ 2 * (heads zs).length + 1 := by
  induction tree generalizing zs with
  | leaf =>
    have z := h.length_le
    rw [word,List.length_singleton] at z
    omega
  | fork k a b l r =>
    cases zs with
    | nil => simp
    | cons z zs =>
      rw [word,List.cons_append,List.cons_prefix_cons] at h
      obtain ⟨rfl,f⟩ := h
      rw [List.length_cons,heads_fork,List.length_cons]
      rcases List.prefix_or_prefix_of_prefix f (List.prefix_append _ _) with g|⟨u,w⟩
      · have := l g;omega
      have v := (List.prefix_append_right_inj _).mp (w.symm ▸ f : word X K a ++ u <+: word X K a ++ word X K b)
      rw [←w,List.length_append,heads_append,List.length_append,heads_count,word_length]
      have := r v
      omega

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
