import FastLDMI.Blocking.Pipe.Tier.NovelSeal

/-! A flat subvisit whose ordinary peer remains available cannot install a new anchor. -/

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

variable {qs rs : List (Packet I X K)} {b₁ b₂ : Receiver X I K Y}
    {a₀ a₁ a₂ : Arrival X I K Y}

variable {ys zs : List (Arrival X I K Y)}

variable {ms ns : List (Mail X I K)} {idx : Y → ℕ} {win : Bool} {y₂ : Y}
    {letter : Mail X I K}

variable {sink : Sink X Y I K} {s t t' : Journal X Y I K}

variable {p : Ports X} {budget : ℕ} {a₁ a₂ : X}


namespace Novel
variable {O P₀ Z₀ : Finset X} {w₀ w₁ : ℕ}

variable {r : Reader I X}

variable {b₀ b₁ b₂ : Memo X I K}
    {s₀ s₁ s₂ s₃ : Tape X I K (Journal X Y I K)}
    {ok : Journal X Y I K → Prop}
    {p₀ p₁ p₂ : Notice X I K (Journal X Y I K)}
    {b : Receiver X I K (Journal X Y I K)}
    {a a' : Arrival X I K (Journal X Y I K)}
    {ys zs : List (Arrival X I K (Journal X Y I K))}
theorem retained_peer
    (v : Prepare c L (logged sink) s₀ a₁ a₂ s₁ none R tr)
    (h : e ∈ ({a₁,a₂} : Finset X))
    (p : e ∈ c.available s₁ O) :
    expense r s₁ ≤ expense r s₀ := by
  cases v with
  | stop => exact le_rfl
  | @lift a μ _ _ _ _ _ _ w =>
    have v := load_anchor (c:=c) (s₀:=s₀) (a₁:=a₁) (a₂:=a₂) (e:=a) (μ:=μ)
    have b := w.both (F:=O) (a₂:=a₂) (v.1.symm ▸ mem_insert_self ..) rfl
    exact (disjoint_left.mp b h p).elim

theorem flat_peer
    (v : FlatRun c L (logged sink) s₀ a₁ a₂ s₁ none R tr)
    (p : a₂ ∈ c.available s₁ O) :
    expense r s₁ ≤ expense r s₀ := by
  unfold FlatRun at v
  split at v
  · exact retained_peer v (mem_insert_self ..) p
  exact retained_peer v (by simp) p

theorem leaf_budget
    (g : Deck.Good A S L c.H ok (logged sink))
    (u : Ready A S L c ok s₀)
    (j : Admitted A S L c φ s₀ j₀)
    (a : ActiveJob c (L \ S) φ s₀ j₀ F p₀.paid)
    (y : Pool c (L \ S) O F)
    (v : Visit A S L c (logged sink) φ ψ s₀ j₀ p₀)
    (e : j₀.tree = .leaf)
    (d : p₀.reply = .loss W)
    (h : c.available s₀ O ⊆ c.available p₀.next O) :
    expense r p₀.next ≤ expense r s₀ := by
  cases v with
  | skip v =>
    rw [visit_price]
    exact bypass_budget (s₁:=_) u j.name.1 (j.peer u).1 v
  | empty =>
    rw [visit_price]
    exact le_rfl
  | @flat s l t μ w p R tr z _ q b v =>
    rcases p with _ | π
    · rw [visit_price]
      have x := j.returned g u e q b v
      have k : j₀.peer c ∈ O := y.own _ j.lane.mem a.right
      have m := h (mem_filter.mpr ⟨k,z.2.2⟩)
      have n : O ⊆ w.book.used := (y.has.trans a.active).trans x.growth.progress.sub
      have st := visit_stage (j₀:=j₀) (S:=S) (L:=L) (c:=c) (ψ:=ψ)
        (p₀:=j₀.returned c w none R tr)
      have z := flat_peer (r:=r) v (st.available x.post n m)
      exact z
    rw [Job.seal,Notice.reply_retire] at d; contradiction
  | win _ q | cont _ q => rw [e] at q; contradiction

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

