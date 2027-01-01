import FastLDMI.Global.Tape.Apply

/-! # Updating the whole extended contact table for one chain -/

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
    (bound : Y.card ≤ a) (limit : mass l ≤ a) (inside : scope l ⊆ Y)
    (depth : l.length ≤ 2^d)

include cfg in
theorem large : Config T K e e M (M^2) β γ R S :=
  ⟨cfg.base,cfg.small,cfg.small.trans (Nat.le_mul_of_pos_left _ (by decide)),
    Nat.one_le_pow _ _ cfg.base,le_rfl,cfg.fuel,cfg.budget,cfg.bits,cfg.active,cfg.labels⟩

include cfg menu ok domain bound limit inside depth in
theorem move_ok (X Z : Matrix U U K) (z : Z = Xᵀ) :
    (move T e M d H Y l X Z).Ensures (· = (congruence l X,(congruence l X)ᵀ))
      (invoice β γ R S M a d l) := by
  apply Ensures.mono _ (cost cfg.base cfg.small bound limit)
  have p (X : Matrix U U K) := applyBlock_ok (large cfg) ok menu depth limit bound domain X
  have q (X : Matrix U U K) : (sync e Y (result l X) Xᵀ).val = (result l X)ᵀ :=
    sync_val _ _ _ _ (fun i h j => clear domain inside h X j)
  have r : (sync e Y (result l X) Z).val = (result l X)ᵀ := by rw [z,q]
  have u := q (result l X)ᵀ
  rw [transpose_transpose] at u
  unfold move
  apply Pulse.fixed (External.sq_val _) (le_of_eq (External.sq_le _))
  apply Pulse.fixed (p X).1 (p X).2
  apply Pulse.fixed r (sync_le ..)
  apply Pulse.fixed (p _).1 (p _).2
  apply Pulse.fixed u (sync_le ..)
  exact ⟨by simp [Pulse.join,congruence],le_rfl⟩

include cfg menu ok domain bound limit inside depth in
theorem table_ok (h : ∀ s ∈ l, Linear s) (B : Matrix U V K) (A : Matrix V V K)
    (w : X = table B A) (z : Z = Xᵀ) :
    (move T e M d H Y l X Z).Ensures
      (· = (table (result l B) A,(table (result l B) A)ᵀ))
      (invoice β γ R S M a d l) := by
  subst X
  exact (move_ok cfg menu ok domain bound limit inside depth _ Z z).post <|
    fun _ p => by rw [p,corresponds h]

end
end FastLDMI.Global.Tape
