import FastLDMI.Global.Feed.Apply

/-! # Advancing one node or splitting into two halves -/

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
variable {g : Rec α V K σ} (ih : Sound β γ R S M a d e Y f g)
    (state : Trace f δ p x l y) (few : size p ≤ M^2) (fits : p.length ≤ 2^e)

include cfg in
theorem begin_ok (h : Trace f δ [u] x l y) :
    (beginStep f u x).Ensures (· = (l,y))
      (budget β γ R S M a d e [u] l + δ - 10) ∧
    10 ≤ budget β γ R S M a d e [u] l + δ := by
  cases h with
  | @cons _ _ _ s l w _ a' b' k h =>
    have p : l = [] := List.length_eq_zero_iff.mp (by rw [h.length,forward_len];rfl)
    subst l
    change Trace f b' [] w [] y at h
    cases h
    have c : (beginStep f u x).Ensures (· = ([s],y))
        (a'+1+(2+1+(2+1+(5+1+4)))) := by
      unfold beginStep
      apply Pulse.fixed k.1 k.2
      apply after_time (n:=2) le_rfl
      apply after_time (n:=2) le_rfl
      apply after_time (n:=5) le_rfl
      exact ⟨rfl,le_rfl⟩
    have z : 1 ≤ work S M a [u] [s] := 
      (one_load cfg.base (show 0 < [s].length by simp) S a).trans (Nat.le_add_right ..)
    have j : 100 ≤ budget β γ R S M a d e [u] [s] :=
      (show 100 ≤ quota β γ R e by unfold quota; omega).trans
        (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) z))
    constructor
    · exact c.mono (by omega)
    omega

include cfg menu ok domain bound limit ih state few fits in
theorem start_ok (p₀ : 1 < p.length) (p₁ : p.length ≤ 2^(d+1)) :
    (start T v M e H Y g p x).Ensures (· = (l,y))
      (budget β γ R S M a (d+1) e p l + δ - 12) ∧
    12 ≤ budget β γ R S M a (d+1) e p l + δ := by
  have h := River.halves p₀ p₁
  have c := graft_ok cfg menu ok domain bound limit ih state few fits
    (q:=(River.cut p p).val.1) (b:=(River.cut p p).val.2) h
  have := c.2
  refine ⟨?_,by omega⟩
  unfold start
  apply Ensures.mono
  · apply after_time (River.cut_ok p p (by omega)).2
    apply after_time (n:=2) le_rfl
    apply after_time (n:=2) le_rfl
    exact c.1
  omega

end
end FastLDMI.Global.Feed
