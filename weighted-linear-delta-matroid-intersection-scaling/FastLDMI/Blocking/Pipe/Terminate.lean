import FastLDMI.Blocking.Pipe.Descent

/-! Totality, independently of possible future joins in the earlier interval. -/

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

namespace Deck
variable {δ : Deck I X}

variable {Y : Type} {y₀ y₁ y₂ : Y} {okay : Y → Prop} {reply : Reply I K}

variable {step : Child X Y I K} [DecidableEq K]
    {t₀ t₁ t₂ : Lane.Tree I}

theorem walk (r : Good A S L δ.H okay step)
    (w : Sound A S L δ b₀) (v : okay y₀) (tag : Option X) (x : I → K) :
    ∃ c s p R t, Walk δ L step b₀ y₀ tag x c s p R t := by
  obtain ⟨n,z⟩ := δ.ceiling b₀ x
  induction n using Nat.strong_induction_on generalizing b₀ y₀ tag x with
  | h n ih =>
    cases e : δ.scan b₀ x with
    | none =>
      obtain ⟨u,t,R,a⟩ := r.total _ v tag δ.anchor (erase δ.H x)
        (b₀.val δ.anchor) (fun _ m => if_pos m) w.blank (w.valid.line w.ready)
      exact ⟨_,_,_,_,_,.done e a⟩
    | some i =>
      obtain ⟨m,f,g,_⟩ := scan_some e
      have l := z _ (unmet.mpr ⟨m,f,g⟩)
      obtain ⟨c,s,p,R,t,u⟩ := ih _ l w v (δ.proxy b₀ i) _ (child w m)
      cases p with
      | some p => exact ⟨_,_,_,_,_,.win e u⟩
      | none =>
        have k := u.valid r w v
        obtain ⟨d,y,_⟩ := returned w m u.persists k
        have b := again w e (u.persists.chain Persists.link) y
        obtain ⟨_,_,_,_,_,a⟩ := ih _ l d k.state tag x b
        exact ⟨_,_,_,_,_,.loss e u a⟩

end Deck
end Memo
end
end FastLDMI.Blocking.Route.Pipe
