import FastLDMI.Global.Tape.Cover
import FastLDMI.Global.Feed.Main

/-! # Forming a chain and applying it to the full shadow relation -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Tape
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Delivery Pulse
noncomputable section

variable {V U W K A B : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] [DecidableEq K]
    {v : Axis V} {e : Axis U} {w : Axis W} {s t : Stage U K}
    {l r z : Pack U K} {S : Finset ℕ} {M m a c d β γ R n i : ℕ}
    {T : MM.Seed} {H : List Tag}
variable {Y : Finset U} {x y j : U} {D : List U}
    {X Z Z' J : Matrix U U K}
variable (cfg : Config T K e (Redo.slots 1) M 1 β γ R S) (menu : Menu S H)
    (ok : Suitable M R γ S l) (domain : Confined l Y)
    (bound : Y.card+mass l ≤ a) (depth : l.length ≤ 2^d)

variable {α σ : Type} {f : Feed.Emitter α U K σ} {p : Feed.Stream α U K}
    {μ ζ : σ} {δ : ℕ}

def premium (β γ R d : ℕ) := 2*Feed.quota β γ R d*(d+1) + 2*fee β γ R d + 50
def scale (S : Finset ℕ) (M a : ℕ) (l : Pack U K) :=
  M^2*(1+a)+stock S M a l

theorem total (h : 0 < M) (b : mass l ≤ a) (z : Feed.size p ≤ a) :
    (Feed.budget β γ R S M a d d p l + δ + 10) + 1 + (2+1+(2+1+
      (2*invoice β γ R S M a d l+1+4))) ≤
    premium β γ R d * scale S M a l + δ := by
  have g : Feed.work S M a p l ≤ 2*scale S M a l := by
    have := Nat.mul_le_mul_left (M^2) b
    have := Nat.mul_le_mul_left (M^2) z
    simp only [Feed.work,scale,load,mul_add,mul_one]
    omega
  have high : 1 ≤ scale S M a l :=
    Nat.add_pos_left (Nat.mul_pos (Nat.one_le_pow _ _ h) (by omega)) _
  have r : Feed.budget β γ R S M a d d p l ≤
      2*Feed.quota β γ R d*(d+1)*scale S M a l := by
    unfold Feed.budget
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)).trans_eq (by ring)
  unfold premium
  change _ + 1 + (2+1+(2+1+(2*(fee β γ R d*scale S M a l)+1+4))) ≤ _
  rw [add_mul (_+_),add_mul, mul_assoc 2 (fee ..)]
  omega

def form (T : MM.Seed) (e : Axis U) (M d : ℕ) (H : List Tag) (Y : Finset U)
    (f : Feed.Emitter α U K σ) (p : Feed.Stream α U K) (μ : σ) (X Z : Matrix U U K) := do
  let h ← Feed.build T e M d H Y f (d+1) p μ
  let l ← Pulse.fst h
  let ζ ← Pulse.snd h
  let r ← cover T e M d H Y l X Z
  Pulse.join ζ r

include cfg menu ok domain bound depth in
theorem form_ok (a₀ : Feed.Trace f δ p μ l ζ) (w : Feed.size p ≤ M^2)
    (c : Feed.size p ≤ a) (z : Z = Xᵀ) :
    (form T e M d H Y f p μ X Z).Ensures
      (· = (ζ,congruence l X,(congruence l X)ᵀ))
      (premium β γ R d * scale S M a l + δ) := by
  have t : mass l ≤ a := (Nat.le_add_left ..).trans bound
  have b := Feed.complete cfg menu ok domain ((Nat.le_add_right ..).trans bound) t
    a₀ w (show p.length ≤ 2^d by rw [← a₀.length];exact depth)
  have v := cover_ok cfg menu ok domain bound depth z
  apply Ensures.mono _ (total cfg.base t c)
  unfold form
  apply Pulse.fixed b.1 b.2
  apply after_time (n:=2) le_rfl
  apply after_time (n:=2) le_rfl
  apply Pulse.fixed v.1 v.2
  exact ⟨rfl,le_rfl⟩

end
end FastLDMI.Global.Tape
