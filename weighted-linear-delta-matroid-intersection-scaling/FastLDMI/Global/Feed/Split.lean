import FastLDMI.Global.Feed.Trace

/-! # Towards adaptive requests, splitting and recombining traces -/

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

theorem Trace.split (h : Trace f δ (p++q) x l y) :
    ∃ r z w a b, l = r++z ∧ δ = a+b ∧ Trace f a p x r w ∧ Trace f b (forward r q) w z y := by
  suffices ∀ n, p.length = n → ∀ (x : σ) q l, Trace f δ (p++q) x l y →
      ∃ r z w a b, l = r++z ∧ δ = a+b ∧ Trace f a p x r w ∧ Trace f b (forward r q) w z y from
    this p.length rfl x q l h
  clear h
  intro n
  induction n generalizing p δ with
  | zero =>
    intro m x q l h
    have := List.length_eq_zero_iff.mp m
    subst p
    exact ⟨[],l,x,0,δ,rfl,(Nat.zero_add _).symm,.nil x,by rwa [forward_nil]⟩
  | succ n ih =>
    intro m x q l h
    cases p with
    | nil => simp at m
    | cons u p =>
      rw [List.cons_append] at h
      cases h with
      | @cons _ _ _ s l w _ a₀ b₀ a t =>
        rw [forward_append] at t
        obtain ⟨r,z,w',r₀,s₀,b,x₀,c,g⟩ := ih (p:=forward [s] p) (by simpa using m) _ _ _ t
        refine ⟨s::r,z,w',a₀+r₀,s₀,by rw [b];rfl,by rw [x₀,add_assoc],.cons a c,?_⟩
        rw [show s::r = [s]++r from rfl,forward_add]
        exact g

end
end FastLDMI.Global.Feed
