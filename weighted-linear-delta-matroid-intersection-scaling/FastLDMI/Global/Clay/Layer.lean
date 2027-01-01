import FastLDMI.Global.Clay.Copies

/-! # Semantic layer independent of its original numbering and chart -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}
    {w₀ : Sheet V U W K} {solver : Heavy.Solver U K}
    {ω : Axis W} {p₀ : Press.Layout U W} {src : (U → K) → ℕ → K}

open Delivery
variable {gift : Gift V W K} {S : Finset ℕ} {lo : Finset V}
    {G' E' : Matrix W V K} {Z' : Info V K} {σ τ : Stage W K} {raw : W → V}

variable (t₀ : Installed γ H C h w₀ X Y s op u p src p₀ gift)
    (v₀ : Good γ C h ι w₀)


structure Layer (γ H : ℕ) (S : Finset ℕ) (C : Finset V) (h j : V) (ι : V → W)
    (raw : W → V) (pool : List W) (x : Bed V K) (φ : V → K) (l : ℤ)
    (X Y : Info V K) (gift : Gift V W K) : Prop where
  best : Top C x.m j
  ready : Fits γ H C h Y gift.child
  budget : Budget γ (C.card - (part C x.m j).card) S gift.up gift.down
  align : Accord ι C (part C x.m j) X Y gift.up
  pair : RoundTrip C ι pool X Y gift.up gift.down
  copies : Copies C ι pool X gift.up
  universal : ∀ {P : Input V K} {q M L} {x' : Bed V K} {φ' : V → K},
    Quiet.Mirror (inside C) h h φ φ' x x' →
    Branch P (inside C) h q M l φ' x' L → Badge.Ready P (inside C) x' L X →
    Alt P.mat → Honest P →
    Badge.Solved P (inside C) h q M Y ∧
      ∀ D, Signal.Passes P (inside C) h q M Y x' L X D raw j gift.up.test

variable {ρ : List W} {x' : Bed V K} {φ' : V → K}
    (u₀ : Layer γ H S C h j ι raw ρ x φ l₀ X Y gift)
include u₀

theorem Layer.change (a : Quiet.Mirror (inside C) h h φ φ' x x') :
    Layer γ H S C h j ι raw ρ x' φ' l₀ X Y gift := by
  refine ⟨?_,u₀.ready,?_,?_,u₀.pair,u₀.copies,fun b => u₀.universal (Clay.trans a b)⟩
  · unfold Spoke.Top
    simp only [groups a,parts a]
    exact u₀.best
  · rw [parts a];exact u₀.budget
  rw [parts a];exact u₀.align

theorem Layer.answer (br : Branch P (inside C) h q M l₀ φ x L)
    (rd : Badge.Ready P (inside C) x L X)
    (alt : Alt P.mat) (hon : Honest P) :
    Badge.Solved P (inside C) h q M Y ∧
      ∀ D, Signal.Passes P (inside C) h q M Y x L X D raw j gift.up.test :=
  u₀.universal (Clay.refl ..) br rd alt hon

omit u₀
include t₀ v₀

theorem Installed.layer (sc : Press.CoversAll S V)
    (r : Function.LeftInverse raw ι) (a : Badge.Contained (inside C) X) :
    Layer γ H S C h (w₀.e w₀.b) ι raw w₀.pool w₀.x w₀.φ w₀.len X Y gift := by
  refine ⟨v₀.best,t₀.ready,?_,t₀.align v₀,t₀.roundTrip v₀ a r,t₀.copies v₀,?_⟩
  · rw [show C.card - (part C w₀.x.m (w₀.e w₀.b)).card = w₀.side.length by
      have := v₀.partition t₀.frame;omega]
    exact t₀.budget v₀ sc
  intro P q M L x' φ' z br rd al ho
  have q₁ := strip (k:=w₀.k) (X:=X) z v₀.span
  have m₁ := cross (X:=X) z v₀.span
  have p₁ := z.quoted _ (v₀.span.mem w₀.k)
  have y := Clay.fork z t₀.fork
  refine ⟨y.solve rd br v₀.center al ho,?_⟩
  intro D
  rw [← v₀.center] at br ⊢
  refine Signal.advances (d:=p₀.live) (γ:=γ) y ?_ ?_ ?_ ?_ ?_ rd br al ho
  · rw [q₁,m₁,p₁];exact t₀.problem
  · rw [q₁,m₁,p₁];exact t₀.valid
  · rw [q₁,m₁,p₁];exact t₀.flows
  · rw [p₁,t₀.up]; exact Press.charges t₀.assigned.toPlaced
  intro j;rw [t₀.address v₀]; exact r _

end
end FastLDMI.Global.Clay
