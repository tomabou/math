import FastLDMI.Global.Write

/-! # Costed results for the output writers -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Dispatch Numeric.Dynamic Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral

noncomputable section

variable {T I K W : Type} [Field K] [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Face T I K} {f f' : Tier.Install.Snapshot T I K}
    {U U' : Store (Axes T I) K} {x x' : Memory T I K}
    {D D' : MatrixD (Axes T I) W}
    {N M u γ κ R d ρ τ fee : ℕ}

variable {s s' : Labeled T I K W} {p : Driver T I K W} {v : Vouchers} {z : Zone}
  {r r' : Runtime T I K W} {q : Request T W} {P : Finset W} {a : W → ℕ}
  {δ : T → ℤ} {G : Square T I K}

open Action Pulse

theorem move_out (a : Axis T) (r : Runtime T I K W) (δ : T → ℤ) (keep : Bool)
    (j : Moved T I K W) :
    ∃ t, calcOn (writeMove a r δ keep j) (changedTo r δ keep j) t ∧
      t ≤ 44+a.len*15 := by
  refine ⟨_,⟨?_,rfl⟩,?_⟩
  · simp only [writeMove,bind_val,Pulse.fst,Pulse.snd,moveMem_val]
    rfl
  have e := moveMem_le a r.mem δ j.1 keep
  exact show 3+(3+((moveMem a r.mem δ j.1 keep).time+1+15)) ≤ _ from by omega

theorem lift_out (a : Axis T) (r : Runtime T I K W) (δ : T → ℤ)
    (p : Rack T I K) (e : Extra T I K) (j : Moved T I K W × Square T I K) :
    let C := p.update r.mem.active j.1.1 e.2
    ∃ t, calcOn (writeLift a r δ p e j) (lifted r δ j e.1.2 C.val) t ∧
      t ≤ 80+a.len*15+C.time := by
  refine ⟨_,⟨?_,rfl⟩,?_⟩
  · simp only [writeLift,bind_val,Pulse.fst,Pulse.snd,moveMem_val]
    rfl
  have e₀ := moveMem_le a r.mem δ j.1.1 false
  simp only [writeLift,bind_time,Pulse.fst,Pulse.snd,Pulse.join,ref_time,ref_val,commit]
  omega

def readScene (B : Numeric.Tree T W) (r : Runtime T I K W) (P : Finset W) := do
  let b ← ref B
  let D ← ref r.grid
  let x ← ref r.mem
  let α ← ref r.digits
  let t ← ref P
  ref (Scene.mk b D x α t)

def askInput {J : Type} (B : Numeric.Tree T W) (r : Runtime T I K W) (P : Finset W)
    (f : W → J) := do
  let s ← readScene B r P
  Pulse.join s f

def highInput (B : Numeric.Tree T W) (r : Runtime T I K W) (P : Finset W)
    (e : Extra T I K) (f : W → ℕ) := do
  let z ← Pulse.fst e
  let G ← Pulse.fst z
  let s ← readScene B r P
  let g ← Pulse.join G f
  Pulse.join s g

def sizeInput (B : Numeric.Tree T W) (r : Runtime T I K W) := do
  let x ← ref r.mem
  let s ← ref x.active
  let t ← Pulse.join r.grid s
  Pulse.join B t

def storeBand (p : Scaling.Task (Packet T I K) (Packet T I K)) (r : Runtime T I K W) :=
  decode r.extra fun e =>
    chain (invoke p (Pulse.join r.mem e)) fun x => calcOn (writeReport r x)

theorem storeBand_det {p : Scaling.Task (Packet T I K) (Packet T I K)} (h : p.Deterministic)
    (r : Runtime T I K W) : Unique (storeBand p r) :=
  by
    apply unique_decode
    intro e
    apply Unique.chain
    · exact unique_invoke (op:=p) h (Pulse.join r.mem e)
    intro x
    exact unique_calc (writeReport r x)

theorem storeBand_run {p : Scaling.Task (Packet T I K) (Packet T I K)}
    {e : Extra T I K} {w : Packet T I K}
    (s : r.extra = some e) (h : p (r.mem,e) w d) :
    storeBand p r (report r w) (3+(4+1+d+1+1+23)) := by
  apply decode_some s
  exact chain_of (run _ h) (show calcOn _ (report r w) 23 from ⟨rfl,rfl⟩)

end
end FastLDMI.Global
