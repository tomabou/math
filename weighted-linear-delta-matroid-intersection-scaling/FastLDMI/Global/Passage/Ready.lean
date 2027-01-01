import FastLDMI.Global.Passage.Span

/-! # All per-stage hypotheses for direct and inverse block application -/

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


structure Segment (c₀ : Settings V W) (R₀ : Register V W K) (P : Input V K)
    (b : Entry V W K) (S : Script V W K) (right : Option (Node V K)) : Prop where
  first : ¬ Leaf b.toNode
  live : Live P b.toNode
  link : Chain c₀.v b S right
  saved : ∃ F X, Held c₀ R₀ F b.toNode X

theorem Segment.child (s : Segment c₀ R₀ P b (c::S) right) :
    descent c₀.v b.toNode = some c.toNode ∧
    Adjacent (atStage true R₀ c.toNode) (atStage true R₀ b.toNode) ∧
    Segment c₀ R₀ P c S right := by
  obtain ⟨t,w,e,F,X,k⟩ := s
  cases e with
  | cons h _ p =>
    obtain ⟨_,_,v,_,q⟩ := Strip.same h w
    obtain ⟨j,y⟩ := child_link k t w h
    exact ⟨h,j,q,v.live w,p,F,y⟩

theorem Segment.ordered (s : Segment c₀ R₀ P b S right) :
    (along true R₀ (b::S)).reverse.IsChain Adjacent := by
  rw [List.isChain_reverse]
  induction S generalizing b with
  | nil => simp [Strip.along]
  | cons c S ih =>
    obtain ⟨_,h,k⟩ := s.child
    exact List.isChain_cons_cons.mpr ⟨h,ih k⟩

theorem Segment.one (s : Segment c₀ R₀ P b S right) (p : c ∈ b::S) :
    Budget c₀.γ (side c₀.v c.toNode) c₀.bands (atStage true R₀ c.toNode) (atStage false R₀ c.toNode)
      ∧ (atStage true R₀ c.toNode).active = c.scope.image c₀.d.real := by
  obtain ⟨t,w,e,F,X,k⟩ := s
  obtain ⟨Y,r⟩ := within_held k (within_cons e w _ p)
  obtain ⟨a,_,_,z,_⟩ := group r (stages t w e _ p)
  exact ⟨a,z.active⟩

theorem Segment.twin (s : Segment c₀ R₀ P b S right) :
    Tape.Twin (along true R₀ (b::S)).reverse (along false R₀ (b::S)) := by
  apply List.forall₂_reverse_iff.mpr
  have t : ∀ z ∈ b::S, Tape.Mirror (atStage true R₀ z.toNode) (atStage false R₀ z.toNode) :=
    fun _ p => (s.one p).1.mirror
  clear s
  generalize b::S = l at *
  induction l with
  | nil => exact .nil
  | cons c l ih =>
    exact .cons (t _ List.mem_cons_self) (ih (fun _ p => t _ (List.mem_cons_of_mem _ p)))

theorem Segment.linear (s : Segment c₀ R₀ P b S right) (phase : Bool) :
    ∀ z ∈ along phase R₀ (b::S), Tape.Linear z := by
  intro z t
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp t
  cases phase
  · exact (s.one y).1.bwd
  exact (s.one y).1.fwd

theorem Segment.domain (s : Segment c₀ R₀ P b S right) (phase : Bool) :
    Confined (along phase R₀ (b::S)) (b.scope.image c₀.d.real) := by
  intro z t
  obtain ⟨c,y,rfl⟩ := List.mem_map.mp t
  have e := (s.one y).2
  have k := (s.one y).1.mirror.active
  have v := image_mono (f:=c₀.d.real) (within_cons s.link s.live _ y).subset
  cases phase
  · rw [← k,e];exact v
  rw [e];exact v

end
end FastLDMI.Global.Passage
