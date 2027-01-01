import FastLDMI.Blocking.Pipe.Prefetch

/-! Prepaid names from both endpoints of the admitted packet. The proof is tied to the actual packet stream. -/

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

variable {m m₁ m₂ : ActiveTape X I K} {q₀ q₁ q₂ q₃ : FullTape X Y I K}
    {a₀ a₁' a₂' : FullNotice X Y I K} {sink : Sink X Y I K}
    {J₀ J₁ J₂ : Journal X Y I K} {n : ℕ}

variable {parent : TaskB I X K} {scene : Face I X K} {trail : TrailB I X K}
    {hook : Hook I X K} {mode skip : Bool} {loan : Option (X × X)}
    {src dst via : Cursor I X K} {gas : Spool.Bill I}
    {letters : List (Mail X I K)} {drv : DriveB I X K}

variable {o₀ o₁ o₂ : List (Mail X I K)} {n₀ n₁ n₂ f₀ f₁ f₂ : ℕ}

variable {listed : Finset X} {δ : Deck I X} {b₃ : Memo X I K}
    {letter : Mail X I K}

variable {notice notice₀ notice₁ notice₂ : FullNotice X Y I K}

variable {right left : Face I X K}

variable {F₀ F₁ : Finset I}

variable {tk : Chit I X K} {cgs cgs₁ cgs₂ : List (Cargo I (Chit I X K))}
    {ep : Pulse I (Mail X I K)} {get : Chit I X K → Cursor I X K}
    {b b' : FullReceiver X Y I K} {a a' : FullArrival X Y I K}
    {qs : List (Packet I X K)} {rs : List (FullArrival X Y I K)}
    {da db : Spool.Bill I}

theorem invoice_some (e : invoice c T a₁ = some i) : i ∈ T ∧ c.ord i = a₁ := by
  unfold invoice rowTable at e
  dsimp only at e
  split at e
  next p =>
    split at e
    next h => exact ⟨Option.some.inj e ▸ h, Option.some.inj e ▸ p.choose_spec⟩
    contradiction
  contradiction

theorem invoice_get (g : Function.Injective c.ord) (w : i ∈ T) :
    invoice c T (c.ord i) = some i := by
  rw [invoice,rowTable_get g,if_pos w]

theorem traced_invoice (o : StrictAnti c.ord) (g : Licensed c T (U.image c.ord) a₁)
    (e : invoice c T a₁ = some i) : i ∈ U := by
  obtain ⟨w,rfl⟩ := invoice_some e
  obtain ⟨j,n,p⟩ := mem_image.mp (g.resolve_right fun f => f i w rfl)
  exact o.injective p ▸ n

theorem paid_entrance (o : StrictAnti c.ord)
    (d : Coherent c S L (U.image c.ord) s₀ qs) (h : Headers qs cgs) :
    demands (preA c (L \ S)) cgs ⊆ U ∧ demands (preB c (L \ S)) cgs ⊆ U := by
  constructor
  · refine demands_subset ?_
    rintro ⟨z,t⟩ m i e
    cases z with
    | item j b =>
      exact traced_invoice o (d.allow _ j.x ⟨j,h j b t m,.inl ⟨rfl,rfl⟩⟩) e
    | leaf | fork => contradiction
  refine demands_subset ?_
  rintro ⟨z,t⟩ m i e
  cases z with
  | item j b =>
    exact traced_invoice o (d.allow _ j.y ⟨j,h j b t m,.inr ⟨rfl,rfl⟩⟩) e
  | leaf | fork => contradiction

def postA (c : Machine I X) (T : Finset I) (z : Mail X I K) :=
  z.tag.bind (invoice c T)

def postB (c : Machine I X) (T : Finset I) (z : Mail X I K) :=
  invoice c T z.anchor

end Conveyor
end Memo
end
end FastLDMI.Blocking.Route.Pipe
