import FastLDMI.Global.Boot
import FastLDMI.Global.Legal.Loaded
import FastLDMI.Canopy.Main

/-! # Mount, export and final bit-array programs -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff

namespace FastLDMI.Global

open Scaling Numeric Numeric.Entry Numeric.Entry.Code Numeric.Dispatch Polar Arbor Tier Tier.Panel
  Tier.Install Tier.Service Tier.Tail Distance Gliding.Numeral Pulse Tier.Emit

noncomputable section
set_option synthInstance.maxSize 1500

abbrev Bank (m i : ℕ) (K : Type) := Machine (width m i) m (Fin i) K
abbrev Slot (m i : ℕ) (K : Type) := State (width m i) m (Fin i) K

variable {K : Type} [Field K] [DecidableEq K] {m i N : ℕ}
    {p : Bank m i K} {v : Vouchers} {k : Prices}
    {S : Seed m i K} {b : Fin i → ℤ}
    {F : Finset (Fin i) → Prop} {g : ℤ}

def terminal (h : 0 < m) (i : ℕ) : Fin (width m i) := ⟨0,by unfold width; omega⟩

def mountTask (h : 0 < m) (p : Bank m i K) :
    Scaling.Task (Arg (Seed m i K) i) (Slot m i K) := fun q s t =>
  let z := boot (ordinal m) p.cfg (terminal h i) q
  s = ⟨z.val,q.1.face q.2.1 q.2.2⟩ ∧ t = z.time

def fetchStore (r : Runtime (Fin (width m i)) (Fin i) K (Fin m)) := do
  let x ← ref r.mem
  let y ← ref x.snap
  ref y.tree

def extractTask (p : Bank m i K) :
    Scaling.Task (Slot m i K) (Canopy (Fin m) (Fin i) K) := fun x =>
  Action.invoke (Harvest.Code.task p.cfg.both p.cfg.right m) (fetchStore x.raw)

def fetchBits (p : Bank m i K) (r : Runtime (Fin (width m i)) (Fin i) K (Fin m)) := do
  let x ← ref r.mem
  let y ← ref x.snap
  let z ← ref y.saved
  let o ← ref z.saved
  tab p.cfg.right (Pulse.bit o)

def readTask (p : Bank m i K) : Scaling.Task (Slot m i K) (Fin i → Bool) := fun x =>
  Action.calcOn (fetchBits p x.raw)

def programs (h : 0 < m) (p : Bank m i K) : StorageOps m i K (Slot m i K) :=
  ⟨mountTask h p,extractTask p,readTask p⟩

theorem det (h : 0 < m) (p : Bank m i K) : (programs h p).Determinate where
  mount u v := ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩
  forest := by
    intro x
    exact Action.unique_invoke (op:=Harvest.Code.task p.cfg.both p.cfg.right m)
      (Harvest.Code.deterministic p.cfg.both p.cfg.right m) (fetchStore x.raw)
  read := by
    intro x
    exact Action.unique_calc (fetchBits p x.raw)

theorem read_val (p : Bank m i K) (r : Runtime (Fin (width m i)) (Fin i) K (Fin m)) :
    Scaling.support (fetchBits p r).val = r.mem.snap.saved.saved := by
  ext j
  rw [Scaling.mem_support]
  exact decide_eq_true_iff

theorem read_le (p : Bank m i K) (r : Runtime (Fin (width m i)) (Fin i) K (Fin m)) :
    (fetchBits p r).time ≤ 12+7*i := by
  have d := tab_le p.cfg.right (p:=Pulse.bit r.mem.snap.saved.saved) (n:=3) (fun _ => le_rfl)
  rw [Axis.length_eq,Fintype.card_fin] at d
  simp only [fetchBits,bind_time,ref_time,ref_val]
  omega

def installCost (N : ℕ) := 2000*N^2
def extractCost (N : ℕ) := 7+2400*(N+1)^2*(bits N+1)
def readCost (i : ℕ) := 12+7*i

end
end FastLDMI.Global
