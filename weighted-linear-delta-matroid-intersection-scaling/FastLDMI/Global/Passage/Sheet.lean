import FastLDMI.Global.Passage.Load

/-! # Charging and locating the side rows in an entry plan -/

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


theorem plan_data (a : Indexed c₀ b) (u : ¬ Leaf b.toNode) (y : b.run = some p) :
    p.sheet.side.length = wing c₀.v b ∧
    (∀ i ∈ p.sheet.side, p.sheet.e i ∉ branch c₀.v b.toNode) ∧
    p.sheet.live = c₀.d.real ∘ p.sheet.e := by
  have t := a.2
  cases z : b.tree with
  | point | pair => exact (u (by simp [Leaf,z])).elim
  | fork l φ x a =>
    simp only [z,y,Option.some.injEq] at t
    obtain ⟨q,rfl,s⟩ := t
    constructor
    · simp only [wing,side,branch,z,s.width,s.heavy]
    refine ⟨fun i e g => ?_,s.data.live⟩
    have f := (s.data.rim.2 _).mp e
    simp only [s.data.scope,s.data.top,s.heavy] at f
    simp only [branch,z] at g
    exact f (mem_part.mp g).2

def mail (d : Depot.Grid V W) (P : Input V K) (F : Matrix W V K) (S : Script V W K) :=
  (S.filterMap Entry.run).map (Slate.packet d P F)

def stamp (ω : Axis W) (γ : ℕ) (b : Entry V W K) :=
  b.run.elim 0 (Windowed.writing ω γ b.toNode)

theorem mail_cons (d : Depot.Grid V W) (P : Input V K) (F : Matrix W V K)
    (e : b.run = some p) (S : Script V W K) :
    mail d P F (b::S) = Slate.packet d P F p :: mail d P F S := by
  simp [mail,e]

theorem width_Slate.packet (a : Indexed c₀ b) (u : ¬ Leaf b.toNode) (y : b.run = some p)
    (P : Input V K) (F : Matrix W V K) :
    (Slate.packet c₀.d P F p).2.length = wing c₀.v b := by
  simp [Slate.packet,Clay.packets,(plan_data a u y).1]

theorem size_mail (z : ∀ b ∈ S, Indexed c₀ b) (g : ∀ b ∈ S, ¬ Leaf b.toNode)
    (P : Input V K) (F : Matrix W V K) :
    Feed.size (mail c₀.d P F S).reverse = tally (wing c₀.v) S := by
  induction S with
  | nil => rfl
  | cons b S ih =>
    obtain ⟨t,z⟩ := List.forall_mem_cons.mp z
    obtain ⟨r,g⟩ := List.forall_mem_cons.mp g
    obtain ⟨p,e⟩ := t.branch r
    rw [mail_cons _ _ _ e,List.reverse_cons,Feed.size_add,ih z g,Feed.size_cons,
      width_Slate.packet t r e,tally_cons]
    exact (by change _ + (_ + 0) = _;omega)

end
end FastLDMI.Global.Passage
