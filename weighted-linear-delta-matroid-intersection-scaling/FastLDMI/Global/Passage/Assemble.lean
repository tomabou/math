import FastLDMI.Global.Passage.Advance

/-! # One pass of the adaptive emitter for the whole changing segment -/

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

variable {R₃ : Register V W K} {F₃ : Matrix W V K}

theorem extend (s : Segment q₀.c R₀ P b S right)
    (r : Runnable q₀.c (b::S)) (g : Stock q₀.c.γ q₀.c.d)
    (e : Event true q₀.c q₀.ω solver P keep b R₃ F₃ R₁ F₁)
    (z : Sweep true q₀.c q₀.ω solver P keep S R₁ F₁ R₂ F₂)
    (k : ClearKeys keep (b::S)) (eq : board R₃ b.toNode = board R₀ b.toNode)
    (tail : Formed q₀ solver P S R₀ R₁ F₁ R₂ F₂) :
    Formed q₀ solver P (b::S) R₀ R₃ F₃ R₂ F₂ := by
  obtain ⟨p,h⟩ := (r _ List.mem_cons_self).branch s.first
  obtain ⟨a,k⟩ := List.forall_mem_cons.mp k
  have x := e.action a
  simp only [Windowed.Action,h,if_true,eq] at x
  obtain ⟨gift,y,v,u,_⟩ := x
  have t := advanced s r g h z k tail.1
  unfold Formed
  rw [along_cons,atStage,y,List.reverse_cons]
  constructor
  · rw [result_add,← tail.1,u];rfl
  rw [mail_cons _ _ _ h,List.reverse_cons,tally_cons,add_comm,stamp,h,Option.elim_some]
  apply Passage.append tail.2
  rw [t]
  exact single v

theorem assembled (s : Segment q₀.c R₀ P b S right)
    (r : Runnable q₀.c (b::S)) (g : Stock q₀.c.γ q₀.c.d)
    (z : Sweep true q₀.c q₀.ω solver P keep (b::S) R₁ F₁ R₂ F₂)
    (k : ClearKeys keep (b::S)) (f : Follows R₀ R₁ (b::S)) :
    Formed q₀ solver P (b::S) R₀ R₁ F₁ R₂ F₂ := by
  induction S generalizing b R₁ F₁ with
  | nil =>
    cases z with
    | cons e z =>
      cases z
      exact extend s r g e (.nil ..) k (f _ List.mem_cons_self) ⟨rfl,.nil _⟩
  | cons c S ih =>
    cases z with
    | cons e z =>
      apply extend s r g e z k (f _ List.mem_cons_self)
      exact ih s.child.2.2 (fun _ t => r _ (List.mem_cons_of_mem _ t)) z
        (fun _ t => k _ (List.mem_cons_of_mem _ t)) (f.next s.live e s.link)

end
end FastLDMI.Global.Passage
