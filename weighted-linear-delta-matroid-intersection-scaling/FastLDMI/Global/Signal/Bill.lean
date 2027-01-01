import FastLDMI.Global.Signal.Counter

/-! # A linked heavy input pays the marked stage -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Signal
open Polar Bundle Arms Arbor Finder Badge
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)} {o : W ≃ U} {s : Slots U}
    {D : Finset V} {J : Finset U} {E : Finset W}

open Finder.Pressure Finder.Shadow Delivery Finder.Inventory
variable {income β γ : ℕ} {Z : Wave W} {τ : Test W} {d : U → W} {raw : W → V}
    {m : Heavy.Machine U K} {p : U} {v : V} {y : U}

variable (f : Fork C X Y e k p x φ l s u m.price)
    (z : Heavy.Problem s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)))
    (a : Heavy.Issued k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)) u m γ)
    (flow : Heavy.Flow k s (X.contact x e) (X.probe x e k φ) b (X.price ∘ e) (x.q (e k)) u m)
    (t : Charges τ d s (X.price ∘ e) (x.q (e k)) l m)
    (r : ∀ j, raw (d j) = e j)



include f z a flow t r in
theorem bill (pos : 0 < l) (n : c ≠ k) (cy : y ∈ J) (dy : s.hub y = b)
    (p : Tracks u s (X.contact x e) (X.probe x e k φ) J c) :
    Ticket (signal raw X (e b) (e y)) τ (J.card-1) (signal raw Y (e k) (e c)) := by
  classical
  intro L v e'
  obtain ⟨i,rfl,o,r'⟩ := t v e'
  obtain ⟨_,_,q⟩ := a.compact
  have he : s.hub i = b := by_contra fun j => o (q.outside i j)
  rw [count_out f a r n o,count_in f.layout r b y _ i he]
  by_cases cheap : J.card - 1 < L
  · apply le_trans _ (Nat.le_add_right ..)
    apply Nat.mul_le_mul_left
    obtain ⟨p,q⟩ := progress z a flow pos o (p.purify a z.toTotal n) n cy dy cheap
    rw [record]; split
    · exact q (r' L (by assumption))
    exact p
  have s₀ := Shadow.score_le L (X.price ∘ e) s.height i b y
  have r₀ : record Prod.fst L (d i) (τ,J.card-1) ≤ 1 := by unfold record;split <;> omega
  refine le_trans (Nat.mul_le_mul (show L ≤ J.card - 1 by omega) (show _ ≤ 12 by omega)) ?_
  rw [mul_comm]
  exact Nat.le_add_left ..

end
end FastLDMI.Global.Signal
