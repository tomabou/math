import FastLDMI.Global.Feed.Step

/-! # Full adaptive stage trace at the same asymptotic rate -/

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

include cfg menu bound in
theorem build_ok (d e : ℕ) (f : Emitter α V K σ) :
    Sound β γ R S M a d e Y f (build T v M e H Y f (d+1)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro p x l y δ h hp m k b ok area w
    cases p with
    | nil => simp at hp
    | cons u p =>
      cases p with
      | nil =>
        have t := begin_ok (a:=a) (d:=d) (e:=e) cfg h
        rw [build]
        apply Ensures.mono
        · apply local_read
          apply local_read
          apply inspect_cons
          apply inspect_nil
          exact t.1
        have := t.2
        omega
      | cons s q =>
        cases d with
        | zero => simp at m
        | succ d =>
          have r := start_ok cfg menu ok area bound w (ih d (by omega)) h b k (by simp) m
          rw [build]
          apply Ensures.mono
          · apply local_read
            apply local_read
            apply inspect_cons
            apply inspect_cons
            exact r.1
          have := r.2
          omega

include cfg menu ok domain bound limit state few fits in
theorem complete :
    (build T v M e H Y f (e+1) p x).Ensures (· = (l,y))
      (budget β γ R S M a e e p l + δ + 10) := by
  cases p with
  | nil =>
    cases state
    change ((([] : Pack V K),x) = ([],x)) ∧ 10 ≤ _+10
    exact ⟨rfl,Nat.le_add_left ..⟩
  | cons u p =>
    exact (build_ok cfg menu bound e e f _ x l y state (by simp) fits fits few ok domain limit).mono
      (Nat.le_add_right ..)

end
end FastLDMI.Global.Feed
