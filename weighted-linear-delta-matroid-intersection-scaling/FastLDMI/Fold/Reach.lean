import FastLDMI.Fold.Track
import FastLDMI.Replay.State

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Fold
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Scant Peel Thaw
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable {E : Fin k → Event V K} {N : ℕ → Matrix V V K} {X : Matrix V V K}
namespace Track
variable (r : Track s E N) (h : Alt X) (w₁ : Unroll.Path P U s)
include r h w₁

theorem before (e : t ≤ k) (d : (w₁.x t).m i = (w₁.x t).m j) :
    trace E N X t i j = form N X t i j := by
  induction e using Nat.decreasingInduction generalizing i j with
  | self => exact congrArg (fun z : Matrix V V K => z i j) (finish E _)
  | of_succ a b ih =>
    let u : Fin k := ⟨a,b⟩
    have v := w₁.step u
    change trace E N X u.val i j = _
    have p : trace E N X u.val = undo (E u) (trace E N X (u.val+1)) := prev .. 
    rw [p]
    by_cases x : i ∈ (s u).scope
    · exact r.agree h _ (fun i d j e => ih (w₁.together d e)) x ((v.closed d).mp x)
    have y := mt (v.closed d).mpr x
    rw [Thaw.off _ _ (by rw [r.scope]; exact fun e => x e.1)]
    exact (ih (v.finer d)).trans (r.away h x y).symm

theorem frozen (e : t ≤ k) (d : (w₁.x t).m i ≠ (w₁.x t).m j) :
    trace E N X 0 i j = trace E N X t i j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let a : Fin k := ⟨t,e⟩
    have n : (w₁.x t).m i ≠ (w₁.x t).m j := fun k => d ((w₁.step a).finer k)
    rw [ih (by omega) n]
    have p : trace E N X a.val = undo (E a) (trace E N X (a.val+1)) := prev ..
    change trace E N X a.val i j = _
    rw [p]
    exact Thaw.off _ _ (by rw [r.scope]; exact w₁.earlier d e (Nat.lt_succ_self _))

theorem read (a : Fin k) (x : i ∈ (s a).scope) (y : j ∈ (s a).scope)
    (d : (w₁.x a).m i ≠ (w₁.x a).m j) :
    trace E N X 0 i j = form N X a i j := by
  rw [r.frozen h w₁ a.isLt.le d]
  have p : trace E N X a.val = undo (E a) (trace E N X (a.val+1)) := prev ..
  rw [p]
  exact r.agree h _ (fun _ b _ c => r.before h w₁ a.isLt (w₁.together b c)) x y

theorem last (d : (w₁.x k).m i ≠ (w₁.x k).m j) :
    trace E N X 0 i j = form N X k i j := by
  rw [r.frozen h w₁ le_rfl d,trace,finish]

end Track

end
end FastLDMI.Fold
