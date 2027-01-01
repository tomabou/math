import FastLDMI.Ridge.Step
import FastLDMI.Canopy.Stages

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}

open Crossing

def Short (s : Fin k → Event V K) :=
  ∀ a j, (s a).row j ≠ 0 → (s a).low.q j ≤ (s a).low.q (s a).hub + 2*(s a).len

def Near (L : Unroll.Path P U s) (i : V) (h : ℕ) (x : ℤ) (q : V → ℤ) :=
  ∀ j, (L.x h).m j = (L.x h).m i →
    q j = (L.x h).q j + across s i h - x

theorem top (L : Unroll.Path P U s) (i : V) (h : ℕ) :
    Near L i h (across s i h) (L.x h).q := by
  intro j _; omega

theorem Near.prev (a : Near L i (u.val+1) x q) (p : i ∈ (s u).scope) :
    Near L i u.val x (dropHub (s u) q) := by
  intro j w
  have z := a j ((L.step u).finer w)
  have r := adj_on (w:=L) p (((L.step u).closed w).mpr p)
  change q j = adjusted L u.succ i j - x at z
  change _ = adjusted L u.castSucc i j - x
  rw [dropHub,z,r]
  omega

theorem Near.off (a : Near L i (u.val+1) x q) (p : i ∉ (s u).scope) :
    Near L i u.val x q := by
  intro j w
  have z := a j ((L.step u).finer w)
  have r := adj_off (w:=L) p (fun t => p (((L.step u).closed w).mp t))
  change q j = adjusted L u.succ i j - x at z
  change _ = adjusted L u.castSucc i j - x
  rw [z,r]

theorem Near.leg (a : Near L i (u.val+1) x q) (p : i ∈ (s u).scope)
    (t : Short s) (d : (s u).scope ⊆ C) :
    Leg C q (s u) (start s i u - x) (start s i u - x + 2*(s u).len) := by
  let e := L.step u
  refine ⟨⟨d,e.hub,Veil.pivot e,fun _ w => e.mask w⟩,?_⟩
  intro j ne nz
  have c := e.mask nz
  have z := a j (((e.scope _).mp c).trans ((e.scope _).mp p).symm)
  change q j = adjusted L u.succ i j - x at z
  rw [adj_on p c,if_neg ne,add_zero,adjusted,Fin.val_castSucc,e.preprice c] at z
  have b := e.minimal nz
  rw [e.preprice c,e.preprice e.hub] at b
  have w := t u j nz
  unfold Crossing.start
  omega

end
end FastLDMI.Ridge
