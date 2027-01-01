import FastLDMI.TS2.Local.Stage

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Local

open Compress Projection Recursive Sparse
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {m n l c N C M : ℕ} {s : Slots V} {h x : V} {w : V → ℕ}
    {B β : Matrix V V K} {f : V → K} {R : Finset V}
    {e : Fin m → V} {π : V → Fin m} {t : Slots (Fin m)}
    {k : Fin m} {Y : Record (Fin m) K} {d : Axis V}
    {ρ : Fin l → V} {α : V ≃ Fin n} {δ : MM.Bank}
    {mix : Fin n → Fin l → K} {P : Strip.Rig (Fin m) (Labels m)}
    {u : Select.Worker m K} {permit : (Fin m → ℕ) → Prop}

variable {get : Chip.Read V K}
variable {mode : Bool} {o : Desk K} {E : ℕ} {z : Chip.Layout V K n}

def stage (o : Desk K) (d : Axis V) (α : V ≃ Fin n)
    (s : Slots V) (x : V) (get : Chip.Read V K) (f : V → K) (w : V → ℕ)
    (z : Chip.Layout V K n) : Pulse (Change V K n) := do
  let k ← Pulse.restrict z.l 0
  Pulse.cases k (fun _ => ref .vacant) (elaborate o d α s x get f w z)

theorem stage_ok (y : o.Valid mode N E) (r₀ : Chip.Sensor B get) (d : Axis V)
    (v : Chip.Fits s h B f w α.symm z R β) (p : allowed mode s w)
    (a : x ∈ Core s h R) (t : n ≤ N) :
    (stage o d α s x get f w z).Ensures
      (Answer s h x w B f) (11+1200*E*((Rim s h).card+2)) := by
  obtain ⟨j,r⟩ := elaborate_ok y r₀ d v p a t ⟨0,v.enough⟩
  simp only [stage,Pulse.Ensures,bind_val,bind_time,Pulse.restrict_val,Pulse.restrict_time,
    dif_pos v.enough,Pulse.cases]
  exact ⟨j,by linarith only [r]⟩

def run (o : Desk K) (d : Axis V) (α : V ≃ Fin n)
    (s : Slots V) (h x : V) (get : Chip.Read V K) (f : V → K) (w : V → ℕ) := do
  let z ← Chip.install d o.seed o.bank α.symm s h x get f w
  stage o d α s x get f w z

theorem run_ok (y : o.Valid mode N E) (r₀ : Chip.Sensor B get) (d : Axis V) (α : V ≃ Fin n)
    (u : s.Total B f) (g : s.hub h = h) (p : allowed mode s w) (t : n ≤ N) (x : V) :
    (run o d α s h x get f w).Ensures
      (Answer s h x w B f) (1300*E*((Rim s h).card+2)) := by
  obtain ⟨c,u₀,v⟩ := y.limit
  have r : ∀ i, w i ≤ d.len := by rw [Axis.length_eq];exact (capped p u).single
  have d₀ := (Axis.length_eq d).le.trans (Strip.dimension α).le
  have b := (card_le_univ (Rim s h)).trans (Strip.dimension α).le
  have a : (Chip.install d o.seed o.bank α.symm s h x get f w).Ensures
      (fun Z => ∃ R β, Chip.Fits s h B f w α.symm Z R β ∧ x ∈ Core s h R)
      ((1400+3*c)*(N+2)*((Rim s h).card+2)) :=
    Chip.install_ok u₀ α.symm x r₀ u g r (by omega) (by omega) (by omega)
  unfold run
  apply Pulse.Ensures.then_le a (m:=11+1200*E*((Rim s h).card+2))
  · have z := Nat.mul_le_mul_right ((Rim s h).card+2) v
    linarith only [z,y.space,Nat.zero_le N,Nat.zero_le (E*(Rim s h).card)]
  rintro z ⟨R,β,q,n⟩
  exact stage_ok y r₀ d q p n t

end Local

end
end FastLDMI.TS2
