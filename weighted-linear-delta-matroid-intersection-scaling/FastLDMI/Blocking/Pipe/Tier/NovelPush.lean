import FastLDMI.Blocking.Pipe.Tier.NovelFirst

/-! Whenever the flat reduction forms a nonzero combination, its new identifier is separate from all ordinary names. -/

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
omit [Fintype I] in
theorem launch_scan
    (u : Ready A S L c ok s₀)
    (h : a₁ ∈ s₀.book.used) (n : s₀.spare = e :: μ)
    (d : slope c.row c.H (s₀.book.val a₁) (s₀.book.val a₂) ≠ 0) :
    let w := c.load s₀ a₁ a₂ e μ
    (c.deck w e).scan w.book (w.book.val a₁) ≠ none := by
  obtain ⟨i,v,z⟩ := spot_lit (o:=c.row) (H:=c.H) (x:=s₀.book.val a₁)
    (fun k => d (by simp [slope,k]))
  simp only [Machine.load,if_neg d]
  intro t
  apply Finset.notMem_empty i
  rw [←Deck.scan_none t]
  apply Deck.unmet.mpr
  have b := u.spare n
  have g := (u.tracks.ordinary _ (u.diag.later v)).1
  have a := ne_of_mem_of_not_mem (u.valid.backed _ g) b
  generalize c.delta s₀ a₁ a₂ = x
  refine ⟨v,?_,?_⟩
  · change (s₀.book.add e x).val a₁ i ≠ 0
    rwa [(old u.valid b h).1]
  change (s₀.book.add e x).key (c.ord i) ≠ (s₀.book.add e x).key e
  rw [(old u.valid b g).2.1]
  simpa [add] using a

theorem cleared
    (g : Deck.Good A S L c.H ok (logged sink))
    (w : Ready A S L c ok s₀)
    (v : Submit c L (logged sink) s₀ none a₁ e s₁ none R tr)
    (m : s₀.listed = insert e Z)
    (f : r.L = L \ c.H)
    (z : (c.deck s₀ e).scan s₀.book (s₀.book.val a₁) ≠ none)
    (a : Required c O R) (l : O ⊆ s₀.book.used)
    (h : c.available s₀ O ⊆ c.available (s₁.blend a₁ a₂ e none) O) :
    r.amount (insert e Z) s₁.child.log ≤ r.amount Z s₀.child.log := by
  cases v with
  | @run b u _ _ _ v =>
    have j := v.valid g (w.deck (m.symm ▸ mem_insert_self ..)) w.good
    obtain ⟨y,t⟩ := w.transfer j.sound.valid v.persists v.same j.state
    exact saved_scan w v m f z a (h.trans
      ((Stage.attach.chain Stage.blend).available y (l.trans t.progress.sub)))

end Novel
end Memo
end
end FastLDMI.Blocking.Route.Pipe

