import FastLDMI.DTree.Submit
import FastLDMI.DTree.Totals

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {x : Ends T} {X : Traverse.State (Axes T I) K}
    {q : Processor K} {d N : ℕ} {R : ℝ} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {u : Registry (name u₀.m)}

/-! # Choosing a mode and handling the empty axis -/

variable [DecidableEq K] {want : Bool}

def send (q : Processor K) (v : Index (Axes T I)) (u : Store (Axes T I) K)
    (x : Ends T) (X : Traverse.State (Axes T I) K) (A : Matrix (Axes T I) (Axes T I) K)
    (J : Stream.Jobs (Axes T I) K k) : Result (Finset (Axes T I)) :=
  match v.list with
  | [] => ⟨∅,steps [.read,.read,.jump,.write]⟩
  | h::_ =>
    let y := submit q v u x h X A J
    ⟨y.value,y.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩

private theorem dispatch_time {c z n : ℕ} (h : (c:ℝ) ≤ R*((z+1000*(n+1)^2:ℕ):ℝ)) (g : 1 ≤ R) :
    ((c+18:ℕ):ℝ) ≤ R*((z+1100*(n+1)^2:ℕ):ℝ) := by
  rw [Nat.cast_add]
  refine (add_le_add h (le_mul_of_one_le_left (by positivity) g)).trans ?_
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by have : 0 < (n+1)^2 := (by positivity); omega)) (zero_le_one.trans g)

theorem send_ok (s : Seat A c U p w P u₀.toBed M)
    (eng : Engine K q N d R) (n : Fintype.card (Axes T I) ≤ N) (ok : admissible s x)
    (a : z.stage k = beginFrom u₀ Y) (l : k ≤ Fintype.card (Axes T I))
    (v : Index (Axes T I)) (σ : Axes T I ≃ Fin m)
    (c : z.contact = Route.roots (z.stage 0)) :
    let y := send q v u₀ x (z.stage 0) z.contact J
    let n := Fintype.card (Axes T I)
    Ticket z σ u₀ Y x y.value ∧
    (y.cost:ℝ) ≤ R * ((allowance d n y.value.card (portion volume J k id)
        (portion area J k id) + 1100*(n+1)^2:ℕ):ℝ) := by
  dsimp only [send]
  cases e : v.list with
  | nil =>
    refine ⟨ticket_empty _ _ _ _ _ (fun i => by simpa [e] using v.contains i),?_⟩
    refine (Nat.cast_le.mpr ?_).trans (le_mul_of_one_le_left (by positivity) eng.large)
    change 4 ≤ _ + 1100*(Fintype.card (Axes T I)+1)^2
    have : 0 < (Fintype.card (Axes T I)+1)^2 := by positivity
    omega
  | cons h t =>
    obtain ⟨b,g⟩ := submit_ok s eng n ok a l v h σ c
    exact ⟨b,dispatch_time g eng.large⟩

def issue (a : Axis T) (r : Axis (Axes T I)) (want : Bool)
    (U : Finset T) (u : Store (Axes T I) K) : Result (Ends T) :=
  if want then
    let y := detect a r U u
    ⟨y.value,y.cost+steps [.read,.jump,.read,.read,.read,.read,.jump,.write]⟩
  else ⟨none,steps [.read,.jump,.write]⟩

structure Requested (s : Seat A c U p w P u₀.toBed M) (want : Bool) (x : Ends T) : Prop where
  permitted : admissible s x
  inside : chosen x ⊆ U
  pair : want = true → (chosen x).card = 2
  absent : want = false → x = none

omit [DecidableEq K] in
theorem accept {s : Seat A c U p w P u₀.toBed M} (v : Strict s x) (ok : Success s) :
    Requested s true x := by
  have z := v.2.mpr ok
  rcases x with _|⟨i,j⟩
  · cases z
  exact ⟨v.1,v.1.2.1,fun _ => by simp [chosen,v.1.1],fun p => Bool.noConfusion p⟩

theorem issue_ok (a : Axis T) (r : Axis (Axes T I)) (s : Seat A c U p w P u₀.toBed M)
    (ok : want = true → Success s) :
    let y := issue a r want U u₀
    Requested s want y.value ∧ y.cost ≤ 3000000000*(r.len+1)^2+8 := by
  cases want with
  | false =>
    exact ⟨⟨trivial,empty_subset _,fun p => Bool.noConfusion p,fun _ => rfl⟩,show 3 ≤ _ by omega⟩
  | true =>
    obtain ⟨v,t⟩ := detect_ok a r s
    exact ⟨accept v (ok rfl),Nat.add_le_add_right t 8⟩

end Root

end
end FastLDMI.DTree
