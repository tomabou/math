import FastLDMI.Global.Passage.Read

/-! # The physical row map of a contiguous deletion -/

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

def ClearKeys (keep : Mask V) (S : Script V W K) :=
  ∀ b ∈ S, ¬ Windowed.Active keep b.toNode

def Runnable (c₀ : Settings V W) (S : Script V W K) :=
  ∀ b ∈ S, Indexed c₀ b

def Positive (S : Script V W K) := ∀ b ∈ S, ¬ Leaf b.toNode

theorem remove (a : Sweep false c₀ ω solver P keep S R₀ F₀ R₁ F₁)
    (r : Runnable c₀ S) (z : ClearKeys keep S) (p : Positive S) :
    F₁ = result (along false R₀ S) F₀ := by
  induction a with
  | nil => rfl
  | @cons b S x F y G _ _ e u ih =>
    obtain ⟨h,r⟩ := List.forall_mem_cons.mp r
    obtain ⟨k,z⟩ := List.forall_mem_cons.mp z
    obtain ⟨f,p⟩ := List.forall_mem_cons.mp p
    obtain ⟨_,g⟩ := h.branch f
    have c := e.action k
    simp only [Windowed.Action,g,Bool.false_eq_true,if_false] at c
    obtain ⟨gift,w,rfl,rfl⟩ := c
    rw [ih r z p,along_cons,Delivery.result,atStage,w]
    rfl

theorem append {α σ : Type} {p q : Feed.Stream α W K} {x y z : σ}
    {f : Feed.Emitter α W K σ} {u v : Pack W K}
    (e : Feed.Trace f n p x u y) (g : Feed.Trace f k (Feed.forward u q) y v z) :
    Feed.Trace f (n+k) (p++q) x (u++v) z := by
  induction e generalizing q with
  | nil =>
    rw [Feed.forward_nil] at g
    simpa using g
  | @cons t r a b s l w d h e j ih =>
    rw [show b::s = [b] ++ s from rfl,Feed.forward_add] at g
    rw [List.cons_append,List.cons_append,add_assoc]
    refine .cons e ?_
    rw [Feed.forward_append]
    exact ih g

theorem single {α σ : Type} {u : Feed.Packet α W K} {x y : σ}
    {f : Feed.Emitter α W K σ} {t : Stage W K}
    (e : (f u x).Ensures (· = (t,y)) n) : Feed.Trace f n [u] x [t] y := by
  exact (Nat.add_zero n) ▸ (Feed.Trace.cons e (Feed.Trace.nil y))

end
end FastLDMI.Global.Passage
