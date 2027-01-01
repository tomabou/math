import FastLDMI.Blocking.Pipe.ShieldRoot

/-! Compatibility of a list of labelled, nonzero inputs. Repeated labels must refer to the same value. -/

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

variable {F G E B₀ : Finset X} {m : Y → ℕ} {n₀ n₁ : ℕ}

variable {courier : Courier step} {base : I → I} {δ : Deck I X}

variable {j : Packet I X K} {z₀ z₁ z₂ : X → X}

variable {b : Receiver X I K Y} {a a' : Arrival X I K Y}
omit [Fintype I]

def Packet.shows (j : Packet I X K) (a : X) (x : I → K) :=
  (a = j.a ∧ x = j.x) ∨ (a = j.b ∧ x = j.y)

def mentioned (v : List (Packet I X K)) (a : X) (x : I → K) :=
  ∃ j ∈ v, Packet.shows j a x

structure Coherent (c : Machine I X) (S L : Finset I) (F : Finset X)
    (s : Tape X I K Y) (v : List (Packet I X K)) : Prop where
  fresh : ∀ a x, mentioned v a x → Outside c a
  allow : ∀ a x, mentioned v a x → Licensed c (L \ S) F a
  promise : ∀ a x, mentioned v a x → Consistent L s a x
  stable : ∀ a x y, mentioned v a x → mentioned v a y → x = y

theorem Consistent.admit (u : Consistent L s₀ a₁ x) (v : Consistent L s₀ a₂ y)
    (e : a₂ = a₁ → y = x) :
    Consistent L (s₀.admit a₁ x) a₂ y := by
  unfold Tape.admit
  split
  · exact v
  refine ⟨v.live,?_,v.separate⟩
  intro t
  by_cases q : a₂ = a₁
  · subst a₂
    simp [Memo.add,e rfl]
  have b := (mem_insert.mp t).resolve_left q
  simpa only [Memo.add,Function.update_of_ne q] using v.same b

theorem Consistent.shield (v : Consistent L s₀ a₁ x)
    (t : Shield s₀ s₁) (p : Stage s₀ s₁ n₀) :
    Consistent L s₁ a₁ x := by
  obtain ⟨l,d,_⟩ := t _ v.separate
  exact ⟨v.live,fun m => ((p.progress.value _ (d m)).2).trans (v.same (d m)),l⟩

variable {qs : List (Packet I X K)}

theorem show_left : mentioned (j :: qs) j.a j.x :=
  ⟨j,List.mem_cons_self,.inl ⟨rfl,rfl⟩⟩

theorem show_right : mentioned (j :: qs) j.b j.y :=
  ⟨j,List.mem_cons_self,.inr ⟨rfl,rfl⟩⟩

theorem show_tail (h : mentioned qs a₁ x) : mentioned (j :: qs) a₁ x := by
  obtain ⟨i,v,m⟩ := h
  exact ⟨i,List.mem_cons_of_mem _ v,m⟩

theorem Coherent.first (u : Coherent c S L F s₀ (j :: qs)) :
    Admissible c S L F s₀ j :=
  ⟨u.fresh _ _ show_left,u.fresh _ _ show_right,u.allow _ _ show_left,u.allow _ _ show_right,
    u.promise _ _ show_left,(u.promise _ _ show_left).admit (u.promise _ _ show_right)
      (fun e => u.stable _ _ _ show_right (e.symm ▸ show_left))⟩

end Memo
end
end FastLDMI.Blocking.Route.Pipe
