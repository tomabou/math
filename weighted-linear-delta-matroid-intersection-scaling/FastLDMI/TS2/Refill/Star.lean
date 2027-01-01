import FastLDMI.TS2.Refill.Peak

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Refill

open Compress Projection
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C : ℕ} {s : Slots V} {h p i j r : V} {w : V → ℕ}
    {B β : Matrix V V K} {f y : V → K} {R J : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k b q : Fin m} {Y : Record (Fin m) K} {a : Axis (Fin m)}
    {D : Finset (Fin m)} {X G : Matrix (Fin m) (Fin m) K}
    {L : List (Fin m)} {v : Fin m → ℕ}

def star (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q : Fin m) := do
  let i ← peak a Y v q
  let d ← read Y.pick i
  Pulse.mask a fun j => do
    let b ← Pulse.equal a j q
    test b (fun _ => ref false) (fun _ => Pulse.bit d j)

theorem star_val (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q : Fin m) :
    (star a Y v q).val = (Y.pick (peak a Y v q).val).erase q := by
  ext i
  simp [star,Pulse.mask_val,Pulse.read,Pulse.equal,test_val,Pulse.bit]

theorem star_time (a : Axis (Fin m)) (Y : Record (Fin m) K) (v : Fin m → ℕ) (q : Fin m) :
    (star a Y v q).time ≤ 24+80*m+19*m^2 := by
  have x := tab_le a (pay_time a Y v q)
  have y (v : Fin m → ℕ) := roll_le a.indices (p:=ref) q (better v) (n:=1) (m:=15)
    (fun _ => le_rfl) (fun i j => by
      simp [better,Pulse.read,Pulse.le,test_time])
  let h := (peak a Y v q).val
  let r (j : Fin m) := do
    let b ← Pulse.equal a j q
    test b (fun _ => ref false) (fun _ => Pulse.bit (Y.pick h) j)
  have z := Pulse.mask_le a (p:=r) (n:=9) (fun i => by
    simp only [r,bind_time,Pulse.equal,test_time,ref_time,Pulse.bit]
    split <;> decide)
  specialize y (tab a (pay a Y v q)).val
  have t : a.indices.length = m := (Axis.length_eq _).trans (Fintype.card_fin _)
  rw [t] at y
  rw [Axis.length_eq,Fintype.card_fin] at x z
  rw [star,bind_time]
  change (peak a Y v q).time + 1 + (3+1+(Pulse.mask a r).time) ≤ _
  rw [peak,bind_time,top]
  linarith

theorem highest (a : Axis (Fin m)) (b : ∃ i ∈ Y.indices, Y.vector i q ≠ 0)
    (v : Fin m → ℕ) :
    let j := (peak a Y v q).val
    j ∈ Y.indices ∧ Y.vector j q ≠ 0 ∧
      ∀ i ∈ Y.indices, Y.vector i q ≠ 0 → Compress.score v (Y.pick i) ≤ Compress.score v (Y.pick j) := by
  have t (i) (m : i ∈ Y.indices) (h : Y.vector i q ≠ 0) :=
    show Compress.score v (Y.pick i)+1 ≤ value Y v q (peak a Y v q).val from
      by
        have u := peak_max a Y v q i
        rw [value,if_pos ⟨m,h⟩] at u
        exact u
  obtain ⟨i,o,k⟩ := b
  by_cases e : (peak a Y v q).val ∈ Y.indices ∧ Y.vector (peak a Y v q).val q ≠ 0
  · refine ⟨e.1,e.2,fun j y z => Nat.le_of_succ_le_succ ?_⟩
    have u := t j y z
    rw [value,if_pos e] at u
    exact u
  have n := t i o k
  rw [value,if_neg e] at n
  omega

end Refill

end
end FastLDMI.TS2
