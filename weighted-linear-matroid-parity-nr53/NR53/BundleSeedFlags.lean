import NR53.BundleBatchRun
import NR53.EchoFlags
import NR53.TraceGridProject
import NR53.LaneCost
import NR53.BundleSortProgram

/-! The header, inverse time and response at every in-range query are preserved by the paid finite copy. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
open Reserve.Recall Skew.Hubs.Guide Classical
variable {o : Reserve.Office F} {p : Tablet F} {V : w.afterHubs.Resolution}
  {order : RankMap} {extras : Mem Recall.Label} {b₀ : EventData w}

/-! Form a grid-free continuation using only the job and the pause actually returned by this run. -/
section
variable {I : Type*} {J : I → Job F} {A : I → X} {B : I → ℝ}

/-! Connect the charged finite readback to the grid transfer and price both on precisely the same pause. -/
namespace EventData

/-! One program for an event from input to the next initialized state. It keeps the output-linked potential in the estimate. -/

end EventData

end

/-! The previous grid-free result supplies the active mask, cardinalities, and all ranks needed for sorting. -/
section
variable {z₀ : Carried F} {base₀ : Mem ℕ} {ρ : Fin n → ℕ}

def priorState (z : Carried F) : Carried F := (bareConfig z.1,z.2)

def toSeed (z : Carried F) : OrderTree.Log.Seed :=
  ((z.1.2.2.1,z.1.2.1),tab false z.1.2.2.1 (Reserve.oldAt z.1.1),z.2.1.2.2.1)

theorem seed_size (h : w.Initialized ρ base₀ z₀) : (toSeed (priorState z₀)).1.1 = n := by
  change z₀.1.2.2.1 = _
  rw [h.map]
  rfl

theorem seed_placed (h : w.Initialized ρ base₀ z₀) :
    let q := toSeed (priorState z₀)
    OrderTree.Log.Placed n q.1.2 q.2.1 q.2.2 w.ranksIn w.dye ρ := by
  simp only [toSeed,priorState,h.map]
  refine ⟨fun i => ?_,fun i a => h.index i (mem_filter.mp a).2,h.inj,fun i => ?_⟩
  · change tab false n (Reserve.oldAt (setup x n (logFactor n)).1) i.val = true ↔ _
    rw [tab_in _ _ i.isLt,w.setup_old]
    simp [ranksIn]
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,w.side_of_row];rfl)

theorem seed_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Carried F) OrderTree.Log.Seed) (C : ℕ),
      ∀ z, (p.run z).1 = toSeed z ∧ (p.run z).2 ≤ C*(z.1.2.2.1+1) := by
  let T := fun z : Carried F => (z.1.2.2.1:ℝ)+1
  have h : Budget T := fun i => by simp [T]
  have e (i : Carried F) : (i.1.2.2.1:ℝ) ≤ T i := by simp [T]
  have q := Fixed.var (F:=F) (X:=Carried F)
  have i := Fixed.var (F:=F) (X:=Carried F × ℕ)
  have z := Paid.input (F:=F) (a:=fun i : Carried F => i) (T:=T)
  have b := q.fst.snd.snd.fst.payTab (.bit false) (fixed_oldAt i.fst.fst.fst i.snd)
    (fun i => i) h e
  obtain ⟨p,C,u⟩ := (z.fst.snd.snd.fst.pair z.fst.snd.fst).pair
    (b.pair z.snd.fst.snd.snd.fst)
  refine ⟨p,C,fun i => ⟨(u i).1,?_⟩⟩
  exact_mod_cast (show ((p.run i).2:ℝ) ≤ C*((i.1.2.2.1:ℝ)+1) from (u i).2)

end

end NR53.Front.Look.ScanEnv
