import FastLDMI.Fold.History
import FastLDMI.Meter.Depth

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
open Replay
variable {Q : Input V K} {a₀ : Action V K} {Y Z₀ : Stripe V K}
  {a₁ : Fin k → Action V K} {w₁ : Unroll.Path P D s}
variable {π : ℕ → V → ℤ} {J₀ : Store V K}
open Replay.Code
open Stability

def depthAt (Y : Stripe V K) (i j : V) := if Y.m i = Y.m j then depth i j (Y.nodes (Y.m i)) else 0

theorem zero (e : Bottom Y) (i j : V) : depthAt Y i j = 0 := by
  rw [depthAt]
  split
  · cases k : Y.nodes (Y.m i) with
    | point | pair => rfl
    | fork => exact (e i _ _ _ _ k).elim
  rfl

theorem add (u : Step P D Y X o Z₀ A₀) (i j : V) :
    depthAt Z₀ i j = (if i ∈ o.scope ∧ j ∈ o.scope then max 0 o.len else 0) + depthAt Y i j := by
  by_cases c : i ∈ o.scope ∧ j ∈ o.scope
  · rw [if_pos c,depthAt,if_pos (((u.scope i).mp c.1).trans ((u.scope j).mp c.2).symm)]
    cases u with
    | @branch _ _ h l f b _ a v =>
      have p : Z₀.m i = h := by simpa [emit,covers] using c.1
      have q : Z₀.m j = h := by simpa [emit,covers] using c.2
      simp only [p,v.tag,depth,depthAt,emit,opening,if_pos p,if_pos q,if_true,v.sub p]
  rw [if_neg c,zero_add,depthAt,depthAt]
  by_cases d : Z₀.m i = Z₀.m j
  · have p : i ∉ o.scope := fun w => c ⟨w,(u.scope j).mpr (d.symm.trans ((u.scope i).mp w))⟩
    have q : j ∉ o.scope := fun w => p ((u.scope i).mpr (d.trans ((u.scope j).mp w)))
    cases u with
    | @branch _ _ h l f b _ a v =>
      have r : Z₀.m i ≠ h := by simpa [emit,covers] using p
      have s : Z₀.m j ≠ h := by simpa [emit,covers] using q
      simp only [depthAt,opening,if_neg r,if_neg s,v.valid.fixed]
  rw [if_neg d,if_neg (mt u.finer d)]

theorem same_joint {J₁ : Store V K}
    (r : Unroll.Path P D s) (u : Unroll.Path Q U E)
    (a : r.x k = stripe J₀) (b : u.x k = stripe J₁)
    (l : ∀ i, (E i).len = (s i).len) (c : ∀ i, (E i).scope = (s i).scope) (i j : V) :
    joint J₁ i j = joint J₀ i j := by
  have go (t : ℕ) (e : t ≤ k) : depthAt (u.x t) i j = depthAt (r.x t) i j := by
    induction t with
    | zero => rw [zero u.bottom,zero r.bottom]
    | succ t ih =>
      let y : Fin k := ⟨t,e⟩
      rw [add (u.step y),add (r.step y),c,l,ih (by omega)]
  have y := go k le_rfl
  rw [a,b] at y; exact y

end
end FastLDMI.Fold
