import FastLDMI.Global.Tape.Move

/-! # Adding all archive addresses to the destination mask -/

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

def addScope (e : Axis U) (Y : Finset U) (l : Pack U K) := do
  let D ← screen e l
  mask e fun i => do
    let a ← bit Y i
    let b ← bit D i
    either a b

theorem addScope_val (e : Axis U) (Y : Finset U) (l : Pack U K) :
    (addScope e Y l).val = zone l Y := by
  ext i
  simp [addScope,bind_val,screen_val,mask_val,Axis.mem_bits,either_val,bit,zone]

theorem addScope_le (e : Axis U) (Y : Finset U) (l : Pack U K) :
    (addScope e Y l).time ≤ 4+e.len*(3+mass l*16+4)+1+(4+e.len*15) := by
  rw [addScope,bind_time]
  refine Nat.add_le_add (Nat.add_le_add_right (screen_le ..) _) (mask_le (n:=11) _ ?_)
  intro i
  simp only [bind_time,bit,either,test_time,ref_time,ite_self]
  decide

def cover (T : MM.Seed) (e : Axis U) (M d : ℕ) (H : List Tag)
    (Y : Finset U) (l : Pack U K) (X Z : Matrix U U K) := do
  let W ← addScope e Y l
  move T e M d H W l X Z

include cfg menu ok domain bound depth in
theorem cover_ok (z : Z = Xᵀ) :
    (cover T e M d H Y l X Z).Ensures (· = (congruence l X,(congruence l X)ᵀ))
      (2*invoice β γ R S M a d l) := by
  have r : Confined l (zone l Y) := fun s p => (domain s p).trans subset_union_left
  have g : (zone l Y).card ≤ a :=
    ((card_union_le ..).trans (Nat.add_le_add_left (scope_len _) _)).trans bound
  have v := move_ok cfg menu ok r g ((Nat.le_add_left ..).trans bound)
    (subset_middle Y _) depth X Z z
  unfold cover
  apply Ensures.mono
  · apply Pulse.fixed (addScope_val ..) (addScope_le ..)
    exact v
  have k : 300 ≤ fee β γ R d :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have b : e.len ≤ M^2 := cfg.small
  have u := Nat.mul_le_mul b (show mass l ≤ a by omega)
  have p := Nat.one_le_pow 2 M cfg.base
  have x : 300*(M^2*(1+a)) ≤ invoice β γ R S M a d l :=
    Nat.mul_le_mul k (Nat.le_add_right ..)
  simp only [mul_add (M^2),mul_one,mul_add e.len,← mul_assoc e.len] at x ⊢
  omega

end
end FastLDMI.Global.Tape
