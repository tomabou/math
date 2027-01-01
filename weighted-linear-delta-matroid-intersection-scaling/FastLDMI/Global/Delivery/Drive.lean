import FastLDMI.Global.Delivery.Center

/-! # Verified delivery of all protected keys and requested rows -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}
variable [DecidableEq K] {g : Tag} {H : List Tag} {Z : Matrix V W K}
    (cfg : Config T K v w M m β γ R S) (ok : Suitable M R γ S l)
    (target : Common l C) (pivot : t ∈ l) (cols : n = C.card) (nz : 0 < n)
    (small : n ≤ a)
variable {Y : Finset V} {X : Matrix V W K}
variable {f : Action V W K} (menu : Menu S H)

include cfg in
theorem center_ok (ih : ∀ k, d = k+1 → Handles β γ M R m a S k f)
    (q : Suitable M R γ S (s::l)) (h : (s::l).length ≤ 2^d)
    (size : mass (s::l) ≤ a) (input : Agrees (zone (s::l) Y) X A) :
    (center w f (scope (s::l)) (s::l) s l X).Ensures
      (Middle (s::l) X A) (inner β γ R S M a d (s::l)) := by
  cases l with
  | nil =>
    apply Ensures.mono _ (inner_leaf cfg.base s)
    exact inspect_nil (leaf_ok cfg (q.cheap _ List.mem_cons_self) input)
  | cons u l =>
    cases d with
    | zero => simp at h
    | succ d => exact center_pair cfg q (ih d rfl) (by simp) h size input l s u

include cfg menu in
theorem drive_ok (d a : ℕ) :
    Handles β γ M R m a S d (drive (K:=K) T v w M m H (d+1)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro l Y X A q p h size limit input
    cases l with
    | nil => simp at p
    | cons s l =>
      have recu : ∀ k, d = k+1 → Handles β γ M R m a S k (drive (K:=K) T v w M m H d) := by
        rintro k rfl
        exact ih k (by omega)
      have b := center_ok cfg recu q h size input
      have z := price_ok (β:=β) (γ:=γ) (R:=R) (S:=S) (a:=a) (m:=m)
        (n:=Y.card) (d:=d) cfg.base cfg.small p
      rw [drive]
      apply Ensures.mono _ z
      apply Ensures.mono
      · apply local_read
        apply local_read
        unfold visit
        apply inspect_cons
        apply Pulse.fixed (screen_val v (s::l)) (screen_le v _)
        apply Ensures.then_do b
        intro Z r
        exact wrap_ok cfg q List.mem_cons_self menu limit input r
      omega

end
end FastLDMI.Global.Delivery
