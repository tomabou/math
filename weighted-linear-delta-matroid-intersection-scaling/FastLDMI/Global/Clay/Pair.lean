import FastLDMI.Global.Clay.Adjacent
import FastLDMI.Global.Signal.Ledger

/-! # Charges and local size of the reversible pair -/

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


structure Budget (γ m : ℕ) (S : Finset ℕ) (σ τ : Stage W K) : Prop where
  mirror : Tape.Mirror σ τ
  fwd : Tape.Linear σ
  bwd : Tape.Linear τ
  price : Cheap (γ+150) S σ
  refund : Cheap (γ+150) S τ
  size : σ.width ≤ (3*γ+2)*(m+1)

include t₀ v₀

theorem Installed.budget (b : Press.CoversAll S V) :
    Budget γ w₀.side.length S gift.up gift.down := by
  have f : Press.CoversAll S U :=
    ⟨b.1,fun n p e => b.2 _ (p.trans ((Spoke.card v₀.span).le.trans (card_le_univ _))) e⟩
  rw [t₀.up,t₀.down]
  unfold emitted Press.pair
  dsimp only
  refine ⟨Tape.stage_mirror ..,Tape.linear t₀.assigned.toPlaced t₀.core,
    Tape.linear t₀.assigned.toPlaced t₀.core,
    Press.natural t₀.assigned.toPlaced t₀.valid f _ _ _ _,
    Press.natural t₀.assigned.toPlaced t₀.valid f _ _ _ _,?_⟩
  rw [← v₀.card t₀.frame]
  exact Press.footprint t₀.core ..

theorem Installed.signal (r : Function.LeftInverse raw ι) (d : Badge.Ready P (inside C) w₀.x L X)
    (a : Branch P (inside C) h q M w₀.len w₀.φ w₀.x L) (al : Alt P.mat) (hon : Honest P) :
    Signal.Passes P (inside C) h q M Y w₀.x L X D raw (w₀.e w₀.b) gift.up.test := by
  rw [t₀.up,← v₀.center]
  rw [← v₀.center] at a
  refine Signal.advances (d:=p₀.live) t₀.fork t₀.problem t₀.valid t₀.flows ?_ ?_ d a al hon
  · exact Press.charges t₀.assigned.toPlaced
  intro j;rw [t₀.address v₀]; exact r _

end
end FastLDMI.Global.Clay
