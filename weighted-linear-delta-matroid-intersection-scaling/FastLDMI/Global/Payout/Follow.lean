import FastLDMI.Global.Payout.Burst

/-! # Successive pressure tickets on a heavy path -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Payout
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault Windowed Strip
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

open Finder.Pressure Finder.Shadow
variable {α θ : Wave W}

theorem Burst.start (a : Burst c₀ R₀ F₀ P D A α)
    (s : Source c₀ P) (y : ¬ Leaf A) :
    Signal.Ticket (Finder.Pressure.blank W) (atStage true R₀ A).test 0 α := by
  cases A with
  | mk C h q t =>
    cases t <;> try exact (y trivial).elim
    exact (a.children s).1

theorem Burst.step (b₀ : Burst c₀ R₀ F₀ P D A α)
    (s : Source c₀ P) (e : descent c₀.v A = some A₁) (p : touched D A₁.scope) :
    ∃ θ, Burst c₀ R₀ F₀ P D A₁ θ ∧
      Signal.Ticket θ (atStage true R₀ A).test
        (portion D A.scope - portion D A₁.scope) α := by
  cases A with
  | mk C h q t =>
    cases t with
    | point | pair => cases e
    | fork l φ x a =>
      obtain ⟨_,g⟩ := live_surface (show Live P (fork C h q l φ x a) from by
        obtain ⟨_,_,_,y,_⟩ := b₀; exact ⟨_,y⟩)
      have u := (hub_ok c₀.v g (show h ∈ C from by
        obtain ⟨_,_,_,y,_⟩ := b₀
        exact (show Live P (fork C h q l φ x a) from ⟨_,y⟩).center)).1
      obtain ⟨rfl,_,_⟩ := Strip.entered (show enter (Depot.level C)
        (family C x.m x.q a (hub c₀.v C x.m h)) = some A₁ from e)
      obtain ⟨θ,y,k⟩ := (b₀.children s).2 _ u p
      exact ⟨θ,y,k rfl⟩

theorem Burst.within (s : Source c₀ P) (w : Within A₁ A)
    (b₀ : Burst c₀ R₀ F₀ P D A α) (p : touched D A₁.scope) :
    ∃ θ, Burst c₀ R₀ F₀ P D A₁ θ := by
  induction w generalizing α with
  | self => exact ⟨_,b₀⟩
  | fork e v ih =>
    obtain ⟨θ,y,_⟩ := (b₀.children s).2 _ e (p.mono v.subset)
    exact ih y p

theorem Burst.pay (s : Source c₀ P) (g : Chain c₀.v b S right)
    (u : Live P b.toNode) (p : ¬ Leaf b.toNode)
    (a : Burst c₀ R₀ F₀ P D b.toNode α) (f : ∀ z ∈ S, touched D z.scope) :
    Signal.Paid (along true R₀ (b::S)).reverse (Finder.Pressure.blank W) α
      (portion D b.scope) := by
  induction g generalizing α with
  | final e =>
    simp only [Strip.along,List.map_singleton,List.reverse_singleton]
    exact (Signal.Paid.single (a.start s p)).mono (Nat.zero_le _)
  | @cons b c S r e _ z ih =>
    obtain ⟨h,_,t,_,k⟩ := Strip.same e u
    obtain ⟨θ,x,y⟩ := a.step s e (f _ List.mem_cons_self)
    have n := ih (t.live u) k x (fun _ w => f _ (List.mem_cons_of_mem _ w))
    rw [along_cons,List.reverse_cons]
    exact (n.join (Signal.Paid.single (t:=atStage true R₀ b.toNode) y)).mono
      (Nat.add_sub_of_le (portion_mono D h)).le

end
end FastLDMI.Global.Payout
