import FastLDMI.Global.Spiral.Prepend

/-! # Fixing the control values and charging their execution -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Global.Spiral
open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Numeric.Dynamic
  Polar Arbor Tier Tier.Panel Tier.Service Distance Gliding.Numeral Tier.Emit Envelope
  Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2300
variable {K : Type} [Field K] [DecidableEq K] {m i N M D B n x y r u t A j b : ℕ}
    {p : Bank (rows i) i K} {v : Vouchers} {k : Prices}
    {ε a c : ℝ} {q : Arithmetic ε} {f : ScaleFees}
    {data : Label m i}

open Finder Cache.SizePlan

variable {z : Blueprint ε} {w : Bounds z} {s : Tied.Source K} {active : Bool}


abbrev Controls (B N m i M : ℕ) := { x : Public // x = shape B N m i M }

/-- Read each scalar into the control environment. -/
def unpack (p : Public) : Pulse Public := do
  let a ← Pulse.fst p
  let p ← Pulse.snd p
  let b ← Pulse.fst p
  let p ← Pulse.snd p
  let c ← Pulse.fst p
  let p ← Pulse.snd p
  let d ← Pulse.fst p
  let p ← Pulse.snd p
  let e ← Pulse.fst p
  let p ← Pulse.snd p
  let f ← Pulse.fst p
  let p ← Pulse.snd p
  let g ← Pulse.fst p
  let p ← Pulse.snd p
  let h ← Pulse.fst p
  let i ← Pulse.snd p
  let u ← Pulse.join h i
  let u ← Pulse.join g u
  let u ← Pulse.join f u
  let u ← Pulse.join e u
  let u ← Pulse.join d u
  let u ← Pulse.join c u
  let u ← Pulse.join b u
  Pulse.join a u

theorem unpack_val (p : Public) : (unpack p).val = p := by
  simp only [unpack,Pulse.bind_val,Pulse.fst,Pulse.snd,Pulse.join]
theorem unpack_time (p : Public) : (unpack p).time = 87 := by
  simp only [unpack,Pulse.bind_time,Pulse.fst,Pulse.snd,Pulse.join]

def stamp (B N m i M : ℕ) : Pulse (Controls B N m i M) :=
  Pulse.verified (P:=fun p => p = shape B N m i M)
    (preset B N m i M >>= unpack) (by rw [Pulse.bind_val,unpack_val,preset_val]) (fun x e => Pulse.ref ⟨x,e⟩)

theorem stamp_time (B : ℕ) (h : Geometry m i N u data) :
    (stamp B N m i data.M).time+1 ≤ 2100*N := by
  simp only [stamp,Pulse.verified_time,Pulse.bind_time,unpack_time,Pulse.ref_time]
  have := preset_time B h
  have := h.pos
  omega

theorem stamp_val (B N m i M : ℕ) :
    (stamp B N m i M).val = (⟨shape B N m i M,rfl⟩ : Controls B N m i M) :=
  Subtype.ext (stamp B N m i M).val.property

def paid (w : Bounds z) : ScaleFees where
  observe n := (table z.q (Bands w)).observe n+2100
  energy := (table z.q (Bands w)).energy
  move := (table z.q (Bands w)).move
  lift := (table z.q (Bands w)).lift

theorem paid_cost (w : Bounds z) : (paid w).Grows ε := by
  have g := table_cost (rates w)
  exact ⟨g.observe.constant 2100,g.energy,g.move,g.lift⟩

theorem covered (w : Bounds z) (a : 2 ≤ A) (p : 0 < M)
    (b : j ≤ (enlarged (table z.q (Bands w)) A).observe N*N*M) :
    j+2100*N ≤ (enlarged (paid w) A).observe N*N*M := by
  have m : 2100*N ≤ A*2100*N*M :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega : 0 < A))).trans
      (Nat.le_mul_of_pos_right _ p)
  change _ ≤ A*((table z.q (Bands w)).observe N+2100)*N*M
  rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
  exact Nat.add_le_add b m

end
end FastLDMI.Global.Spiral
