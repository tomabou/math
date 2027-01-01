import FastLDMI.Global.Restore

/-! # Recomputing the persistent zone and setting up the full table -/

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

variable {t m : ℕ} {cpu : Machine t m I K} {dsk : Runtime (Fin t) I K (Fin m)}
  {cell : State t m I K} {node : Frame t m I K}

open Numeric.Machine

def runNum {L J : Type} {f : L → J} (q : Prog f) (a : Pulse L) : Action J :=
  fun y t => y = f a.val ∧ t = a.time+1+q.time a.val

theorem unique_num {L J : Type} {f : L → J} (q : Prog f) (a : Pulse L) :
    Unique (runNum q a) := fun u v => ⟨u.1.trans v.1.symm,u.2.trans v.2.symm⟩

def zoneArgs (n M Q u : ℕ) := do
  let a ← Pulse.join Q u
  let b ← Pulse.join M a
  Pulse.join n b

def zoneTask (p : Machine t m I K) (l : Finset (Fin t)) :=
  chain (runNum (Prog.count t) (ref l))
    (fun j => runNum (Prog.makeZone p.n) (zoneArgs p.n p.data.M p.cut j))

theorem zone_unique (p : Machine t m I K) (l : Finset (Fin t)) : Unique (zoneTask p l) := by
  apply Unique.chain
  · exact unique_num (Prog.count t) (ref l)
  intro j
  exact unique_num (Prog.makeZone p.n) (zoneArgs p.n p.data.M p.cut j)

theorem zone_cost (p : Machine t m I K) (l : Finset (Fin t)) (a : t ≤ p.n) (u : 0 < p.n) :
    ∃ c, zoneTask p l (Zone.make p.n p.data.M p.cut l.card) c ∧ c ≤ 19000*p.n^2 := by
  let j := l.card
  let q := (p.n,p.data.M,p.cut,j)
  let c := (Prog.count t).time l
  let b := (Prog.makeZone p.n).time q
  refine ⟨2+c+1+(15+b),?_,?_⟩
  · have e : runNum (Prog.count t) (ref l) j (2+c) := ⟨rfl,rfl⟩
    have h : j ≤ p.n := (Finset.card_le_univ _).trans (by simpa using a)
    apply chain_of e
    exact ⟨(Zone.compute_eq h).symm,rfl⟩
  have x : c ≤ 18000*p.n^2 :=
    ((Prog.count t).time_le l).trans ((Nat.le_add_left ..).trans
      (Prog.budget_bound (m:=0) u a (Nat.zero_le _)))
  have y : b ≤ 256*(p.n+1) :=
    (Nat.le_add_right ..).trans (Prog.zone_time p.n q ((0,false,none),0,0,0))
  have w := Nat.le_self_pow (by decide : 2 ≠ 0) p.n
  omega

def writeStart (r : Runtime T I K W) (z : Zone) (x : Memory T I K) := do
  let b ← ref (some z)
  commit {r with mem := x,phase := b}

def writeUpper (r : Runtime T I K W) (z : Zone) (x : Memory T I K)
    (Z : Mat (Axes T I) K) (j : Square T I K × Cargo T I K) := do
  let G ← Pulse.fst j
  let C ← Pulse.snd j
  let t ← ref (some z)
  let i ← Pulse.join G Z
  let pair ← Pulse.join i C
  let e ← ref (some pair)
  commit {r with mem := x,phase := t,extra := e}

def launch (r : Runtime T I K W) (z : Zone) (x : Memory T I K)
    (Z : Mat (Axes T I) K) (G : Square T I K) (C : Cargo T I K) :=
  {r with mem := blank x,phase := some z,extra := some ((G,Z),C)}

variable [DecidableEq K]

def buildInput (x : Memory T I K) (Z : Mat (Axes T I) K) := do
  let s ← ref x.snap
  let t ← ref s.tree
  Pulse.join t Z

def rebuild (p : Driver T I K W) (r : Runtime T I K W) (z : Zone) (x : Memory T I K) :=
  chain (calcOn (blankOut x)) fun y =>
  chain (calcOn (restore p.cfg r.seed y)) fun Z =>
  chain (Action.invoke p.high.rebuild (buildInput y Z)) fun G =>
  calcOn (writeUpper r z y Z G)

def resetAction (p : Machine t m I K) (r : Runtime (Fin t) I K (Fin m)) :=
  chain (zoneTask p r.mem.active) fun z =>
  chain (calcOn (Panel.reset p.cfg.right r.mem)) fun x =>
  branch z.high (rebuild p r z x) (calcOn (writeStart r z x))

theorem rebuild_unique (h : p.high.rebuild.Deterministic)
    (r : Runtime T I K W) (z : Zone) (x : Memory T I K) :
    Unique (rebuild p r z x) := by
  apply Unique.chain
  · apply unique_calc
  intro y
  apply Unique.chain
  · apply unique_calc
  intro Z
  apply Unique.chain
  · apply unique_invoke
    exact h
  intro G
  apply unique_calc

theorem reset_unique (h : cpu.high.rebuild.Deterministic)
    (r : Runtime (Fin t) I K (Fin m)) : Unique (resetAction cpu r) := by
  apply Unique.chain
  · apply zone_unique
  intro z
  apply Unique.chain
  · apply unique_calc
  intro m
  exact unique_branch _ (rebuild_unique (p:=cpu) h _ _ _) (unique_calc _)

theorem rebuild_run {C : Cargo T I K} (e : (restore p.cfg r.seed (blank x)).val = A)
    (a : p.high.rebuild (x.snap.tree,A) (G,C) d) (z : Zone) :
    rebuild p r z x (launch r z x A G C)
      (17+1+((restore p.cfg r.seed (blank x)).time+1+(8+1+d+1+1+35))) := by
  apply chain_of (show calcOn (blankOut x) (blank x) 17 from ⟨rfl,rfl⟩)
  apply chain_of (show calcOn (restore p.cfg r.seed (blank x)) A _ from ⟨e.symm,rfl⟩)
  apply chain_of (Action.run (buildInput (blank x) A) a)
  exact ⟨rfl,rfl⟩

end
end FastLDMI.Global
