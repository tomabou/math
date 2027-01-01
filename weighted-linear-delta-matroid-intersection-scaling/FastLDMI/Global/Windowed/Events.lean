import FastLDMI.Global.Windowed.Trace

/-! # A single metered step in either direction -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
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


theorem Unaltered.change (A : Node V K) (R₀ : Register V W K) (x : Option (Item V W K)) :
    Unaltered (Slate.change R₀ A.hub A.scope.card x) R₀ A := by
  intro i k y
  exact Slate.other _ _ (not_and_or.mp fun t => y (Prod.ext t.1 t.2))

theorem emitted (z : Prepared c₀.v c₀.γ c₀.d C h x φ l p) :
    Unaltered (emitter c₀.v ω solver (Slate.packet c₀.d P F₀ p) R₀).val.2 R₀
      (fork C h q l φ x a) := by
  simp only [emitter,emitAt,Slate.packet,bind_val,Pulse.fst,Pulse.snd,ref_val,
    insertGift,record_val,Pulse.join,z.name,z.amount]
  exact .change _ _ _

theorem step_on (y : ¬Active keep b.toNode) (v : Unaltered R₀ R₁ b.toNode)
    (w : Action phase c₀ ω solver P b R₀ F₀ R₁ F₁) :
    Event phase c₀ ω solver P keep b R₀ F₀ R₁ F₁ :=
  ⟨v,by rw [if_neg (show ¬keep b.hub b.scope.card from y)];exact w⟩

theorem erase (g : Stock c₀.γ c₀.d) (v : Seek.Form c₀.v c₀.γ c₀.d P b)
    (m : Live P b.toNode) (n : ¬Active keep b.toNode) (f : Full c₀ R₀ F₀ b.toNode) :
    ∃ F₁, Event false c₀ ω solver P keep b R₀ F₀ R₀ F₁ ∧
      Out c₀ R₀ F₀ b.toNode R₀ F₁ := by
  cases v with
  | @point C h q =>
    obtain ⟨L,m⟩ := m
    change Real P (inside C) h q L .point at m
    cases m with
    | point y =>
      refine ⟨_,step_on n (fun _ _ _ => rfl) ?_,Cot.point_stop y f⟩
      exact ⟨rfl,Cot.point_run (b:=Manual.leaf W C h q .point) false rfl⟩
  | @pair C h q F J _ =>
    obtain ⟨L,m⟩ := m
    change Real P (inside C) h q L (.pair F J) at m
    cases m with
    | pair y =>
      refine ⟨_,step_on n (fun _ _ _ => rfl) ?_,Cot.pair_stop y g f⟩
      exact ⟨rfl,Cot.pair_run (b:=Manual.leaf W C h q (.pair F J)) false rfl⟩
  | fork y x =>
    obtain ⟨gift,u,w⟩ := Vault.remove g m f
    exact ⟨_,step_on n (fun _ _ _ => rfl) ⟨gift,u,rfl,rfl⟩,w⟩

end
end FastLDMI.Global.Windowed
