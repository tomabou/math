import FastLDMI.Blocking.Pipe.Payment

/-! An arbitrary reserved endpoint set can be combined with a full search and its resumption visits. -/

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

def Machine.fresh (c : Machine I X) (s : Tape X I K Y) (tr : Lane.Tree I) :=
  (unspent c.slot c.ord s.listed s.book (tr.visited.image c.base)).image c.ord

theorem Deck.Walk.limit (g : Deck.Good A S L c.H okay step)
    (meter : Deck.Meters step okay m) (h : Function.Injective c.ord)
    (u : Ready A S L c okay s₀) (v : Ready A S L c okay s₁)
    (p : Stage s₀ s₁ n₀) (known : e ∈ s₁.listed)
    (t : Deck.Walk (c.deck s₁ e) L step s₁.book s₁.child tag x b₀ y₀ ans R tr)
    (z : Stage (s₁.transfer b₀ y₀) s₂ n₁)
    (rich : Rich c φ s₀ F R)
    (separate : Disjoint (c.fresh s₁ tr) E)
    (source : E ⊆ c.available s₀ F)
    (target : ans = none → Disjoint E (c.available s₂ F))
    (initial : s₁.child = s₀.child) (last : s₂.child = y₀)
    (acts : s₂.listed.card + Deck.anon tag ≤ s₀.listed.card + E.card) :
    Limit c m s₀ F (Notice.out s₂ a₁ ans R tr) 1 := by
  let δ := c.deck s₁ e
  let U := δ.origins tr
  have sound := v.deck known
  have valid := t.valid g sound v.good
  obtain ⟨d,w⟩ := v.transfer valid.sound.valid t.persists t.same valid.state
  have cover : ∀ i ∈ U, c.ord i ∈ F := by
    intro i l
    obtain ⟨j,f,rfl⟩ := mem_image.mp l
    exact (rich.cover _ (t.covers f) ((t.scope g sound v.good).1 f)).1
  have lv : U.card ≤ F.card := by
    rw [←card_image_of_injective U h]
    exact card_le_card (image_subset_iff.mpr cover)
  have vault : Deck.Vault δ s₁.book (insert e F) U :=
    ⟨mem_insert_self _ _,fun i v => mem_insert_of_mem (cover i v),
      insert_subset_iff.mpr ⟨(v.known _ known).1,rich.active.trans p.progress.sub⟩⟩
  have names := t.names g meter sound v.good vault Subset.rfl
  rw [←last,initial] at names
  exact raw_limit lv (bound_group p z t.persists rich.active) names acts
    (t.amortized g sound v.good vault Subset.rfl)
    (payment h u d p w z rich.active cover separate source target)

end Memo
end
end FastLDMI.Blocking.Route.Pipe
