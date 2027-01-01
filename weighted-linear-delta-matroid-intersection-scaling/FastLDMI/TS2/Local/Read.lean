import FastLDMI.TS2.Local.Prepared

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

variable {mode : Bool} {o : Desk K} {E : ℕ} {z : Chip.Layout V K n}

variable {get : Chip.Read V K} {U : Type} [DecidableEq U] [Fintype U]

def clipR (a : Axis U) (e : U → V) (get : Chip.Read V K) :=
  fill a a fun i j => do
    let k ← read e i
    let l ← read e j
    get k l

theorem clipR_val (a : Axis U) (e : U → V) (r : Chip.Sensor B get) :
    (clipR a e get).val = B.submatrix e e := by
  ext i j
  exact r.val (e i) (e j)

theorem clipR_time (a : Axis U) (e : U → V) (r : Chip.Sensor B get) :
    (clipR a e get).time ≤ 6+a.len*(8+a.len*76) := by
  apply fill_time _ _ (n:=72)
  intro i j
  have z := r.time (e i) (e j)
  simp only [bind_time,bind_val,Pulse.read]
  omega

def inputR (a : Axis U) (e : U → V) (π : V → U) (s : Slots V) (get : Chip.Read V K)
    (f : V → K) (w : V → ℕ) := do
  let g ← localize a e π s
  let A ← clipR a e get
  let t ← pull a e f
  let l ← pull a e w
  let x ← Pulse.join t l
  let y ← Pulse.join A x
  Pulse.join g y

theorem inputR_val (a : Axis U) (e : U → V) (π : V → U) (s : Slots V)
    (r : Chip.Sensor B get) (f : V → K) (w : V → ℕ) :
    (inputR a e π s get f w).val = (project s e π,B.submatrix e e,f ∘ e,w ∘ e) := by
  simp only [inputR,bind_val,Pulse.join,localize_val,pull_val,clipR_val a e r]

theorem inputR_time (a : Axis U) (e : U → V) (π : V → U) (s : Slots V)
    (r : Chip.Sensor B get) (f : V → K) (w : V → ℕ) :
    (inputR a e π s get f w).time ≤ 36+a.len*(45+a.len*76) := by
  have b := localize_time a e π s
  have c := clipR_time a e r
  have l := pull_time a e f
  have m := pull_time a e w
  simp only [inputR,bind_time,Pulse.join]
  linarith

end Local

end
end FastLDMI.TS2
