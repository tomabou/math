import FastLDMI.Global.Feed.Work

/-! # Cost of preparing the upper half after deciding the lower half -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Feed
open Delivery Pulse
noncomputable section

variable {V W K α σ : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W] [DecidableEq K]
    {Y : Finset V} {i : V} {j : W} {v : Axis V}
    {T : MM.Seed} {β γ M R m n a d e L δ : ℕ}
    {s t : Stage V K} {l r z : Pack V K} {H : List Tag} {S : Finset ℕ}
variable {u w : Packet α V K} {p q b : Stream α V K}
    {f : Emitter α V K σ} {x y : σ} {D E : List (V → K)}
variable (cfg : Config T K v (Redo.slots 1) M 1 β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l) (domain : Confined l Y)
    (bound : Y.card ≤ a) (limit : mass l ≤ a)

theorem ordinary_price {b i : ℕ} (c : Weight M n i L (load S M a l) b) :
    price β γ R S M a (width L) n e l ≤ 20*tax β γ R*(e+1)*b := by
  have h : width L*n ≤ 2*b := by
    have k : width L ≤ L+1 := by unfold width; omega
    have y := Nat.mul_le_mul k c.high
    rw [add_mul,one_mul,mul_comm L] at y
    have := c.scale
    have := c.base
    omega
  have r : b ≤ (e+1)*b := Nat.le_mul_of_pos_left _ (by omega)
  have f := Nat.mul_le_mul_left (10*(e+1)) c.block
  unfold price
  rw [mul_comm 20, mul_assoc (tax ..), mul_assoc (tax ..)]
  apply Nat.mul_le_mul_left
  simp only [mul_assoc 10,mul_assoc 20] at f ⊢
  omega

theorem charge {b i : ℕ} (h : Weight M n i L (load S M a l) b) :
    takePrice β γ R S M a L n e l + (100 + i*100 + L*50) ≤ quota β γ R e*b := by
  have a := ordinary_price (β:=β) (γ:=γ) (R:=R) (e:=e) h
  have := h.width
  have := h.base
  have := h.pos
  have := h.scale
  have := h.count
  unfold takePrice quota
  rw [add_mul 1000]
  simp only [mul_add (M^2),mul_add L,← mul_assoc (M^2),← mul_assoc L,
    mul_comm L (M^2)]
  omega

def transfer (T : MM.Seed) (v : Axis V) (M e : ℕ) (H : List Tag)
    (Y : Finset V) (l : Pack V K) (p : Stream α V K) := do
  let D ← gather p
  let E ← pass T v M e H Y l D
  pack p E

include cfg menu ok domain bound limit in
theorem transfer_ok (h : l.length ≤ 2^e) (g : size p ≤ M^2) :
    (transfer T v M e H Y l p).Ensures (· = forward l p)
      (takePrice β γ R S M a (size p) Y.card e l + (10+p.length*50+size p*38)) := by
  have r := pass_ok cfg menu ok domain bound limit h (D:=flat p) g
  unfold transfer
  apply Ensures.mono
  · apply Pulse.fixed (gather_val ..) (gather_le ..)
    apply Pulse.fixed r.1 r.2
    exact ⟨pack_val ..,pack_le ..⟩
  unfold size
  omega

end
end FastLDMI.Global.Feed
