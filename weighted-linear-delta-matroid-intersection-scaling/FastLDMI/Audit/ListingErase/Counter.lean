import FastLDMI.Global.Concrete.Root

/-! # Use the already paid address count for all cache axes

Slot lengths are the control field computed by the setup program. The
reference list of entries is confined to the proofs connecting that
count with the actual scatter loop. The loop itself only sees the list
obtained by the metered enumeration. -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.ListingErase
open Global Global.Concrete Global.Spiral Tier.Emit
noncomputable section
set_option synthInstance.maxSize 2400
set_option maxHeartbeats 360000
set_option maxRecDepth 3400
set_option linter.unusedSectionVars false

variable {V A : Type} [Fintype V] [DecidableEq V] {m i N B u : ℕ} {data : Label m i}

def addressAxis (v : Axis V) (s : ℕ) : Axis (V ⊕ Fin s) :=
  Axis.sum v (Axis.fin s ⟨0,0,0,0⟩)

def aligned (s : ℕ) (l : List A) (h : l.length = s) : Pulse (Fin s → A) :=
  h ▸ Pulse.vector l

def addresses (v : Axis V) (γ s : ℕ) (h : (Depot.enumerate v γ).val.length = s) :=
  Pulse.verified (P:=fun l => l.length = s) (Depot.enumerate v γ) h (aligned s)

theorem addresses_eq (v : Axis V) (γ : ℕ)
    (h : (Depot.enumerate v γ).val.length = (Depot.entries v γ).length) :
    addresses v γ (Depot.entries v γ).length h = Depot.addresses v γ := by
  have e {l r : List (V × ℕ)} (p : l = r) (w : l.length = r.length) :
      aligned r.length l w = Depot.aligned l r p := by cases p; rfl
  unfold addresses Depot.addresses Pulse.verified
  rw [e (Depot.enumerate_val v γ) h]

def assemble (v : Axis V) (γ s : ℕ) (h : (Depot.enumerate v γ).val.length = s) := do
  let a ← addresses v γ s h
  let m ← Pulse.tab v fun i => Pulse.ref (inl i : V ⊕ Fin s)
  let g ← Pulse.tab (addressAxis v s) fun w => do
    let p ← Depot.decode a w
    Pulse.fst p
  let t ← Pulse.tab (addressAxis v s) fun w => do
    let p ← Depot.decode a w
    Pulse.snd p
  let _ ← Pulse.ref g
  let _ ← Pulse.ref m
  Pulse.ref (Depot.Grid.mk m g t)

theorem assemble_eq (v : Axis V) (γ : ℕ)
    (h : (Depot.enumerate v γ).val.length = (Depot.entries v γ).length) :
    assemble v γ (Depot.entries v γ).length h = Depot.make v γ := by
  unfold assemble
  rw [addresses_eq]
  rfl

theorem count_ready (x : Controls B N m i data.M) :
    (Depot.enumerate (both m i) x.fan).val.length = x.slots := by
  rw [Depot.enumerate_val,x.slots_ok]

theorem from_columns (x : Controls B N m i data.M) :
    (columns (axesLength m i).val x.fan).val = x.slots := by
  rw [axes_val,columns_val,x.slots_ok]

def runtime (z : Hardware) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u data) (x : Controls B N m i data.M)
    (s : ℕ) (ok : (Depot.enumerate (both m i) x.fan).val.length = s) :
    Cache.Rig (Term m i) (Fin i) K s where
  terms := ordinal _
  src := inl (Global.terminal h.vertex_pos i)
  axes := both m i
  ω := addressAxis (both m i) s
  mm := z.kernels
  β := 0
  γ := x.fan
  R := 2*x.scale
  M := data.M
  N := N
  a := x.scale
  b := x.levels
  baseSize := x.base
  correctSize := x.base_ok
  bands := ∅
  plan := do
    let d ← assemble (both m i) x.fan s ok
    let v ← Cache.SizePlan.tags x.levels
    Pulse.join d v
  solver := fun _ => Falcon.solve x.localDepth
  seed := z.kernels.thin


theorem runtime_eq (z : Hardware) (K : Type) [Field K] [DecidableEq K]
    (h : Geometry m i N u data) (x : Controls B N m i data.M) :
    runtime z K h x x.slots (count_ready x) = resize x.slots_ok (z.raw K h x) := by
  suffices ∀ (s : ℕ) (e : (Depot.entries (both m i) x.fan).length = s)
      (w : (Depot.enumerate (both m i) x.fan).val.length = s),
      runtime z K h x s w = resize e (z.raw K h x) from this _ _ _
  intro s e w
  cases e
  unfold runtime
  simp only [assemble_eq]
  rfl

end
end FastLDMI.Audit.ListingErase
