import FastLDMI.Global.Passage.Offside

/-! # Exact request seen after all earlier stages in a band -/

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

theorem side_unchanged (s : Segment q₀.c R₀ P b S right)
    (r : Runnable q₀.c (b::S)) (g : Stock q₀.c.γ q₀.c.d)
    (h : b.run = some p) (z : Sweep true q₀.c q₀.ω solver P keep S R₁ F₁ R₂ F₂)
    (k : ClearKeys keep S) (i : Fin p.n) (m : i ∈ p.sheet.side) :
    F₁ (q₀.c.d.real (p.sheet.e i)) = F₂ (q₀.c.d.real (p.sheet.e i)) := by
  have u := (plan_data (r _ List.mem_cons_self) s.first h).2.1 i m
  apply no_change z (fun _ y => r _ (List.mem_cons_of_mem _ y)) k
    (fun _ y => stages s.first s.live s.link _ (List.mem_cons_of_mem _ y))
    (C:=branch q₀.c.v b.toNode)
  · cases S with
    | nil => simp
    | cons c S =>
      obtain ⟨e,_,v⟩ := s.child
      rw [branch_step e]
      exact fun _ y => (within_cons v.link v.live _ y).subset
  exact fun z => u ((Depot.real g).mp z)

theorem advanced (s : Segment q₀.c R₀ P b S right)
    (r : Runnable q₀.c (b::S)) (g : Stock q₀.c.γ q₀.c.d)
    (h : b.run = some p) (z : Sweep true q₀.c q₀.ω solver P keep S R₁ F₁ R₂ F₂)
    (k : ClearKeys keep S)
    (x : F₁ = result (along true R₀ S).reverse F₂) :
    Feed.forward (along true R₀ S).reverse [Slate.packet q₀.c.d P F₂ p] =
      [Slate.packet q₀.c.d P F₁ p] := by
  have q : ∀ t ∈ (along true R₀ S).reverse, Tape.Linear t := by
    intro t u
    exact s.linear true _ (List.mem_cons_of_mem _ (List.mem_reverse.mp u))
  have t := Slate.pass (p:=p) (d:=q₀.c.d) (X':=F₂) q
    (fun _ h₁ => by rw [← x]; exact side_unchanged s r g h z k _ h₁) P
  rw [← x] at t
  exact congrArg (fun i => [i]) t

end
end FastLDMI.Global.Passage
