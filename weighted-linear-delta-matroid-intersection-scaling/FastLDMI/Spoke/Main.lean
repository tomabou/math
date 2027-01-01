import FastLDMI.Spoke.Length

open Matrix Finset LDMI
open scoped Matrix Classical
namespace FastLDMI.Spoke
open Scan Scan.State Star
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {D : Data V K} {M : Model D} {s t : State V K} {i j k : V}
    {H : Finset V} {a : Option V} {d : Axis V} {l r : List V} {n m : ℕ}

/-! Deterministic first-contact partition with a distinguished star.
The vertices of that star are listed in l, all remaining vertices in r.
Nothing in the execution asks for the valid-state invariant. -/

open Tick Scan.Machine
variable [DecidableEq K]

def split (d : Axis V) (D : Data V K) (l r : List V) :
    Tick (State V K × (V → K)) := do
  let s ← run (Code.makeInit d K) D
  let q ← pulse (triple r)
  let t ← repeatScan d D l r q s
  let y ← run (Code.labels d K) (D,t)
  pair t y

theorem split_ok (d : Axis V) (e : Fan D H) (u : Row H l r) (x : M.Facts) :
    let z := split d D l r
    z.val.1.Closed M ∧ z.val.2 = z.val.1.label D ∧
      z.time ≤ 52000*(d.len+1)*(r.length+1) := by
  obtain ⟨_,h,v⟩ := sizes u d
  have y : quota D H (initial D) ≤ 3*(r.length+1) := by
    rw [h];exact quota_bound (initial_valid x) e
  obtain ⟨w,t⟩ := main_loop d (initial_valid x) e u (.inl y)
  have b := t.trans (estimate d u _)
  have a := run_le (Code.makeInit d K) D
  obtain ⟨g,p⟩ := triple_ok r
  have j := run_le (Code.labels d K) (D,(repeatScan d D l r (3*(r.length+1)) (initial D)).val)
  simp only [split,bind_val,run_val,pulse,g,Tick.pair,Pulse.join,bind_time]
  refine ⟨w,trivial,?_⟩
  ring_nf at b j ⊢
  omega


end
end FastLDMI.Spoke
