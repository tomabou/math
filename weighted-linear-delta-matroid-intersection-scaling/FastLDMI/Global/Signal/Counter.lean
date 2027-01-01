import FastLDMI.Global.Signal.Root

/-! # A counter in the permanent ambient coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}

open Finder.Pressure Finder.Shadow Delivery Finder.Inventory
variable {income β γ : ℕ} {Z : Wave W} {τ : Test W} {d : U → W} {raw : W → V}
    {m : Heavy.Machine U K} {p : U} {v : V} {y : U}


def signal (raw : W → V) (X : Info V K) (h v : V) : Wave W :=
  ⟨fun L i => score L X.price X.height (raw i) h v,fun _ _ => score_le ..⟩

def Ticket (x : Wave W) (τ : Test W) (amount : ℕ) (y : Wave W) :=
  Advance Prod.fst Prod.snd x (τ,amount) y

theorem start (τ : Test W) (income : ℕ) (raw : W → V) (X : Info V K) (h v : V) :
    Ticket (blank W) τ income (signal raw X h v) := by
  classical
  intro L i _
  refine le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right ..)
  change 0+record Prod.fst L i (τ,income) ≤ _
  apply le_trans _ (score_pos ..)
  unfold record;split <;> omega

theorem count_out {i' : U} (f : Fork C X Y e k p x φ l s u m.price)
    (a : Heavy.Issued k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)) u m γ)
    (r : ∀ j, raw (d j) = e j)
    (n : c ≠ k) (o : i' ∉ m.special) (L : ℕ) :
    (signal raw Y (e k) (e c)).value L (d i') =
      score L (grow m.price k l) m.height i' k c := by
  obtain ⟨_,_,t⟩ := a.compact
  have ne : i' ≠ k := fun g => o (g.symm ▸ t.blank)
  rw [← f.rates,a.ranks]
  simp only [signal,r,Shadow.score,Shadow.charge,Function.comp_apply,f.stamp.height,
    if_neg n,if_neg ne]

theorem count_in (f : Frame X x e s) (r : ∀ j, raw (d j) = e j) (b y : U) :
    Takes (signal raw X (e b) (e y)) d (X.price ∘ e) s b y := by
  intro L i _
  rw [f.height]
  simp only [signal,r,Shadow.score,Shadow.charge,Function.comp_apply]

end
end FastLDMI.Global.Signal
