import FastLDMI.Global.Passage.Form

/-! # Rows outside the newly mounted heavy descendant remain available -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Passage
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip Payout
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}

variable {phase : Bool} {solver : Solver K}

variable {left right mid : Option (Node V K)} {blocks : List (Script V W K)} {δ : ℕ}

variable {stream : Feed.Stream (Plan V W K) W K}
variable {q₀ : Device V W} {U₀ Z₀ : Matrix W W K}

def Local (d : Depot.Grid V W) (C : Finset V) (F G : Matrix W V K) :=
  ∀ w, ¬area d C w → F w = G w

def Follows (R R' : Register V W K) (S : Script V W K) :=
  ∀ b ∈ S, board R' b.toNode = board R b.toNode

theorem no_change (z : Sweep true c₀ ω solver P keep S R₀ F₀ R₁ F₁)
    (r : Runnable c₀ S) (t : ClearKeys keep S) (p : Positive S)
    (h : ∀ b ∈ S, b.scope ⊆ C) : Local c₀.d C F₀ F₁ := by
  induction z with
  | nil => exact fun _ _ => rfl
  | cons e _ ih =>
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp r
    obtain ⟨b,t⟩ := List.forall_mem_cons.mp t
    obtain ⟨u,p⟩ := List.forall_mem_cons.mp p
    obtain ⟨x,h⟩ := List.forall_mem_cons.mp h
    obtain ⟨_,g⟩ := a.branch u
    have y := e.action b
    simp only [Windowed.Action,g,if_true] at y
    obtain ⟨_,_,_,_,v⟩ := y
    exact fun _ w => (v _ (fun k => w (Depot.subarea x k))).trans (ih r t p h _ w)

theorem Follows.next (f : Follows R₀ R₁ (b::S)) (u : Live P b.toNode)
    (g : Windowed.Event phase c₀ ω solver P keep b R₁ F₁ R₂ F₂)
    (z : Chain v b S right) : Follows R₀ R₂ S := by
  cases z with
  | final => exact by intro i y;cases y
  | cons d _ t =>
    have s := Strip.same d u
    intro i p
    have h := (card_le_card (within_cons t (s.2.2.1.live u) _ p).subset).trans_lt
      s.2.1
    have t : i.toNode.key ≠ b.toNode.key := fun e => h.ne (congrArg Prod.snd e)
    exact (g.one _ _ t).symm.trans (f _ (List.mem_cons_of_mem _ p))

end
end FastLDMI.Global.Passage
