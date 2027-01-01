import FastLDMI.TS2.Local.Read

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

def solve (u : Select.Worker m K) (k : Fin m) (p : Panel (Fin m) K) := do
  let g ← Pulse.fst p
  let f ← Pulse.snd p
  let A ← Pulse.fst f
  let y ← Pulse.snd f
  let t ← Pulse.fst y
  let w ← Pulse.snd y
  u g A t w k

theorem solve_ok (q : Select.Solves u N c permit)
    (d : Scope e s t (Core s h R)) (a : Skeleton s h R w B f β)
    (v : t.Total (B.submatrix e e) (f ∘ e)) (y : Function.LeftInverse π e)
    (p : permit (w ∘ e)) (r : Projection.Limit s w N) (k : Fin m) :
    (solve u k (t.hub,B.submatrix e e,f ∘ e,w ∘ e)).Ensures
       (Refill.Reduced s h R w B f β e π t k) (18+c) := by
  obtain ⟨b,t⟩ := q.call v _ p (r.enter d) k
  simp only [solve,Pulse.Ensures,bind_time,bind_val,Pulse.fst,Pulse.snd]
  exact ⟨⟨a,d,y,b⟩,by omega⟩

def body (o : Desk K) (d : Axis V) (α : V ≃ Fin n)
    (s : Slots V) (x : V) (get : Chip.Read V K) (f : V → K) (w : V → ℕ)
    (e : Fin m → V) (ρ : Fin l → V) (mix : Fin n → Fin l → K) (π : V → Fin m) : Pulse (Patch V K m) := do
  let z ← o.tuning m
  let r := o.sheets m z
  let _ ← ref m
  let P := r.rig
  let _ ← ref P.T
  let u ← ref r.worker
  let b ← inputR P.d e π s get f w
  let k ← read π x
  let G ← solve u k b
  complete d P o.bank α s x e ρ π mix k G b

end Local

end
end FastLDMI.TS2
