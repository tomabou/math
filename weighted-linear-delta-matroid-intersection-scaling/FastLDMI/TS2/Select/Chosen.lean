import FastLDMI.TS2.Select.Charge

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

structure Picked (s : Slots (Fin m)) (B : Matrix (Fin m) (Fin m) K)
    (f : Fin m → K) (w : Fin m → ℕ) (N : ℕ) (Q : Fin n → Finset (Labels m))
    (X : Matrix (Fin n) (Fin m) K) (P : Front.Picks (Fin n) K m) : Prop
    extends Batch s B f w Q X where
  choice : Front.Choice (prices Q w N) X univ P
  full : s.Total B f
  limit : Projection.Limit s w N

def key (Q : Fin n → Finset (Labels m)) (P : Front.Picks (Fin n) K m)
    (j : Fin P.length) := extract (Q (Front.code P j))

namespace Picked
variable (t : Picked s B f w N Q X P)
include t

theorem seen (j : Fin P.length) :
    s.Success B f (key Q P j) (Front.back P j) := by
  apply (t.signal (Front.code P j) _).mpr
  rw [dotProduct_comm,t.choice.unit,if_pos rfl]
  exact one_ne_zero

theorem legal (j : Fin P.length) : Port.Distinct s.hub (key Q P j) :=
  (Compress.pairProbe.mp (t.seen j)).1

theorem response (j : Fin P.length) (y : Fin m → K) :
    s.Success B f (key Q P j) y ↔ y ⬝ᵥ X (Front.code P j) ≠ 0 :=
  t.signal _ _

theorem covers (h : s.Success B f D y) :
    ∃ j, y ⬝ᵥ X (Front.code P j) ≠ 0 ∧ Compress.score w D ≤ Compress.score w (key Q P j) := by
  obtain ⟨i,v,c⟩ := t.best D y h
  obtain ⟨j,p,q⟩ := t.choice.hit _ (mem_univ i) (by rw [dotProduct_comm];exact v)
  rw [prices_of_success t.limit ((t.signal i y).mpr v),prices_of_success t.limit (t.seen j)] at q
  exact ⟨j,by rw [dotProduct_comm];exact p,c.trans q⟩

theorem spans (z : ∀ j, X (Front.code P j) ⬝ᵥ y = 0) : ∃ c : K, y = c • f := by
  apply t.full.spans
  intro d _ r
  obtain ⟨j,c,_⟩ := t.covers r
  apply c
  rw [dotProduct_comm,z j]

theorem orth (j : Fin P.length) : X (Front.code P j) ⬝ᵥ f = 0 := by
  by_contra h
  rw [dotProduct_comm] at h
  have p := (Compress.pairProbe.mp ((t.response j f).mpr h)).2
  exact one_ne_zero (p 0 1 (-1) (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun j _ => by simp)).2.1

end Picked

end Select

end
end FastLDMI.TS2
