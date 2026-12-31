import Rank2.Forest.ExposureRulesOk

/-! Retain a symmetric spanning tree from a complete scan
of the initial edge table. The decision tree branches only
on the Boolean results of those paid probes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}
open Polynomial
variable {A B : Request m} {P Q : Claim m} {f : Gear d m k} {l : ℕ}

structure Opening (M : Surface m K) : Prop where
  local_ : Local M.lhs M.mid M.rhs (Support.all m)
  active : Live M
  atomic : Atomic (system local_ active) Set.univ
  linked : Linked (system local_ active) Set.univ
  mark : Marked (normal M)

def initialRequest (m : ℕ) : Request m := fun _ _ M => Opening M

def readEdge (p : PairAt m) : Tag m := .edge p.1 p.2

def recordsRoads (v : PairAt m → Bool) (G : Roads m) :=
  ∀ p ∈ G.arcs, v p = true

variable {v : PairAt m → Bool}

omit [DecidableEq K] in
theorem snapshot_road (x₀ : Fin m) (e : Opening M)
    (h : answers Finset.univ readEdge v K (normal M)) : ∃ G : Roads m, recordsRoads v G := by
  let E := fun i j => v (i,j) = true
  have hc : Star.Spread E Set.univ := (linked e.local_ e.active e.linked).mono
    (fun i _ j _ e => (h (i,j) (Finset.mem_univ _)).mpr e)
  have hs : ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, E i j → E j i := by
    intro i _ j _ he
    exact (h (j,i) (Finset.mem_univ _)).mpr ((system e.local_ e.active).symm
      ((h (i,j) (Finset.mem_univ _)).mp he))
  obtain ⟨G,hg⟩ := spanning hc (Set.mem_univ x₀) hs
  exact ⟨G,fun ⟨i,j⟩ e => hg e⟩

theorem useRoad (hg : recordsRoads v G) :
    before (signed (initialRequest m) Finset.univ readEdge v) (need G (start m)) := by
  intro K _ M h
  have e : Opening M := h.1
  exact ⟨Shield.initial e.local_ e.active e.atomic (fun {i j} he =>
    (h.2 (i,j) (Finset.mem_univ _)).mp (hg _ he)),e.mark⟩

def startW (f : Gear d m k) :=
  m*m*askFee k + bill f 0 (capacity m)

theorem startup (f : Gear d m k) (x₀ : Fin m) :
    Solves f 0 (startW f) (initialRequest m) := by
  have he : (Finset.univ : Finset (PairAt m)).card = m*m := by simp [PairAt]
  unfold startW
  rw [←he]
  apply allBits _ readEdge
  intro v
  by_cases hn : ∃ G : Roads m, recordsRoads v G
  · obtain ⟨G,hg⟩ := hn
    exact (strategy f G x₀).infer (useRoad hg)
  exact unsat x₀ (fun e => hn (snapshot_road x₀ e.1 e.2))

end Rank2.Expose.Device

