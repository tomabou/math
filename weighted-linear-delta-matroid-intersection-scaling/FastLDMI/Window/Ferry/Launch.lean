import FastLDMI.Window.Ferry.Finish
import FastLDMI.Distance.Execute

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ferry
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}

variable {δ : Motion.Decision (Axes T I) K} {s : Scan.State (H (Axes T I)) K}
    {y₀ : Numeric.Face T I K} {r₀ : Tier.Record I} {α : I → ℤ}

variable {f : Tier.Install.Snapshot T I K} {g : ℤ} {v₀ : W}
open Tier.Panel (Actual)

variable {κ : ℕ} {out : Epoch.Output (Axes T I) K}

open Pulse hiding steps
variable [DecidableEq K] {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W}

def liftOne (t : Finset T) (u : ℤ) (q : Axes T I → ℤ) (i : Axes T I) := do
  let k ← Pulse.read q i
  view i (fun j => do
    let b ← bit t j
    test b (fun _ => ref k) (fun _ => intAdd k u)) (fun _ => ref k)

def liftAll (v : Axis (Axes T I)) (x : Store (Axes T I) K) (t : Finset T) (u : ℤ) :=
  let a := Pulse.tab v (liftOne t u x.q)
  (⟨Tier.Weak.set x a.val x.B,a.time+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.write,.write,.write,.write,.write,.write]⟩ : Result (Store (Axes T I) K))

theorem liftAll_ok (v : Axis (Axes T I)) (x : Store (Axes T I) K) (t : Finset T) (u : ℤ) :
    let a := liftAll v x t u
    a.value = boost x t u ∧ a.cost ≤ 40*(v.len+1) := by
  refine ⟨?_,?_⟩
  · have h : (Pulse.tab v (liftOne t u x.q)).val = height u (dead I t) x.q := by
      funext i
      cases i with
      | inl j =>
        by_cases h : j ∈ t <;>
          simp [tab_val,liftOne,view,bit,Pulse.read,h,test,intAdd,height,dead]
      | inr => rfl
    simp only [liftAll,h,boost,elevate]
  have h : ∀ i, (liftOne t u x.q i).time ≤ 20 := by
    intro i
    cases i with
    | inl j =>
      by_cases h : j ∈ t <;>
        simp [liftOne,view,bit,Pulse.read,h,test,intAdd]
    | inr => exact show 8 ≤ 20 by decide
  change (Pulse.tab v (liftOne t u x.q)).time+20 ≤ _
  have := Pulse.tab_le v h
  omega

def launch (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (u : ℤ) :=
  let m := Pulse.eval (Distance.Program.partners v K Unit) ()
  let a := Pulse.eval (Distance.Program.mark t₀ w v K) (f.tree,B.pos,t,F)
  let r := Pulse.mask v (fun _ => ref true)
  let j := liftAll v f.tree t u
  let y := Epoch.travel v β m.val f.bank.owner r.val a.val 0 u j.value
  (⟨y.value,m.time+a.time+r.time+j.cost+y.cost+
    steps [
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.write,.write,.write,.write,.write,.write,.write,.write]⟩ : Result (Epoch.Output (Axes T I) K))

theorem launch_ok (t₀ : Axis T) (w : Axis W) (v : Axis (Axes T I))
    (β : MM.Bank) (B : Tree T W) (f : Tier.Install.Snapshot T I K)
    (t : Finset T) (F : Finset W) (u : ℤ) :
    let y := launch t₀ w v β B f t F u
    let z := Epoch.travel v β mate f.bank.owner univ (terms I (moving B t F)) 0 u (boost f.tree t u)
    y.value = z.value ∧ y.cost ≤ z.cost + 350*(v.len+1) := by
  obtain ⟨j,c⟩ := liftAll_ok v f.tree t u
  have h : (Pulse.mask v (fun _ => ref true)).val = univ := by
    ext i; simp [Pulse.mask_val,Axis.mem_bits]
  have r := Pulse.mask_le v (p:=fun _ => ref true) (fun _ => show (Pulse.ref true).time ≤ 1 from le_rfl)
  have m := Pulse.eval_le (Distance.Program.partners v K Unit) ()
  have a := Pulse.eval_le (Distance.Program.mark t₀ w v K) (f.tree,B.pos,t,F)
  dsimp only [launch,steps,List.length_nil,List.length_cons]
  rw [j,h]
  refine ⟨rfl,?_⟩
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add m a) r) c) _) _)
  rw [Nat.add_right_comm _ _ 80,Nat.add_comm _ (Epoch.travel ..).cost]
  exact Nat.add_le_add_left (by omega) _

end Ferry

end
end FastLDMI.Gliding
