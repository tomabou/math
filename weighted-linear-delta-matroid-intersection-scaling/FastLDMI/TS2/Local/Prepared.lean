import FastLDMI.TS2.Sparse.Complete
import FastLDMI.TS2.Select.Main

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

def access (mode : Bool) (m : ℕ) : (Fin m → ℕ) → Prop :=
  if mode then Oracle.all m else Oracle.zero m

def allowed (mode : Bool) (s : Slots V) (w : V → ℕ) :=
  w = if mode then s.height else 0

theorem issue {mode : Bool} (u : allowed mode s w) (e : Fin m → V) :
    access mode m (w ∘ e) := by
  cases mode
  · have y : w = 0 := u
    rw [y];rfl
  exact trivial

theorem capped {mode : Bool} (u : allowed mode s w) (a : s.Total B f) :
    Projection.Limit s w (Fintype.card V) := by
  rw [u]
  split
  · exact height a.toValid a.all
  exact blank ..

structure Sheet (K : Type) (m : ℕ) where
  rig : Strip.Rig (Fin m) (Labels m)
  worker : Select.Worker m K

def Sheet.Valid (o : Sheet K m) (mode : Bool) (N E : ℕ) :=
  ∃ c C M, Select.Solves o.worker N c (access mode m) ∧ Strip.Limit o.rig K M C ∧
    c + (Strip.rate C o.rig.l+530)*M^2*o.rig.T ≤ E*m

structure Desk (K : Type) where
  seed : MM.Seed
  bank : MM.Bank
  /-- Local parameters are assembled at the actual, data-dependent size m. -/
  tuning : ℕ → Pulse (ℕ × ℕ)
  sheets : ∀ m, ℕ × ℕ → Sheet K m

structure Desk.Valid (o : Desk K) (mode : Bool) (N E : ℕ) : Prop where
  space : N+2 ≤ E
  limit : ∃ c, Chip.Limit K o.seed o.bank (N+2) c ∧ (1400+3*c)*(N+2) ≤ E
  wide : ∀ n m l, n ≤ N → m ≤ N → l ≤ N → TimeSplit.time o.bank K n m l ≤ E*(l+m+1)
  solver : ∀ m, 0 < m → m ≤ N → (o.tuning m).Ensures (fun r => (o.sheets m r).Valid mode N E) (E*m)

end Local

end
end FastLDMI.TS2
