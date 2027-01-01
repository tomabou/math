import FastLDMI.DTree.Apply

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

/-! # Materializing the tight root and the terminal rows

The small corner has four scalar entries. The other two blocks are
rectangular arrays created by the same scalar fill operation as at the
interior nodes.
-/

def cache (v : Index V) (u : Store V K) : Result (Matrix V V K) :=
  let c := v.table (fun i j => Tag.gated id u.q u.B (some i) (some j))
  ⟨Matrix.of c.value,c.cost+steps [.read,.read,.read,.read,.read,.jump,.write]⟩

omit [Fintype V] in
theorem cache_ok (v : Index V) (u : Store V K) :
    (cache v u).value = tight u.q u.B ∧ (cache v u).cost ≤ 60*(v.len+1)^2 := by
  obtain ⟨x,y⟩ := v.table_spec (fun i j => Tag.gated id u.q u.B (some i) (some j))
    (tight u.q u.B) (fun i j => by rw [tight_apply]; rfl) (k:=32) (fun _ _ => le_rfl)
  dsimp only [cache]
  rw [x]
  exact ⟨rfl,by dsimp only [steps,List.length_cons,List.length_nil];nlinarith [Nat.zero_le v.len]⟩

def cellFee := steps [
  .read,.jump,.read,.read,.read,.jump,.read,.read,.write,.read,
  .read,.jump,.read,.read,.write,.read,.read,.read,.read,.jump,
  .read,.read,.read,.jump,.read,.read,.read,.read,.add,.write]

def frame (v : Index (Axes T I)) (x : Ends T) (B : Matrix (Axes T I) (Axes T I) K) :
    Result (Matrix Bool Bool K × Matrix Bool (Axes T I) K) :=
  let e := Index.bools.table (fun i j => ⟨edge x B i j,cellFee⟩)
  let r := Index.bools.fill (fun _ => (0:K)) fun i =>
    let f := v.fill 0 (fun j => ⟨rows x B i j,cellFee⟩)
    ⟨f.value,f.cost+steps [.read,.read,.read,.read,.read,.jump,.write]⟩
  ⟨(Matrix.of e.value,Matrix.of r.value),e.cost+r.cost+steps [
    .write,.write,.write,.write,.write,.read,.read,.read,.read,.jump,
    .read,.read,.read,.read,.jump,.read,.read,.write,.write,.write]⟩

omit [Fintype T] [Fintype I] in
theorem frame_ok (v : Index (Axes T I)) (x : Ends T) (B : Matrix (Axes T I) (Axes T I) K) :
    (frame v x B).value = (edge x B,rows x B) ∧ (frame v x B).cost ≤ 522+74*v.len := by
  obtain ⟨u,y⟩ := Index.bools.table_spec (fun i j => ⟨edge x B i j,cellFee⟩) (edge x B)
    (fun _ _ => rfl) (k:=30) (fun _ _ => le_rfl)
  have z (i : Bool) := v.fill_spec 0 (fun j => ⟨rows x B i j,cellFee⟩)
    (rows x B i) (fun _ => rfl) (n:=30) (fun _ => le_rfl)
  obtain ⟨p,t⟩ := Index.bools.fill_spec (fun _ => (0:K)) (fun i =>
    let f := v.fill 0 (fun j => ⟨rows x B i j,cellFee⟩)
    ⟨f.value,f.cost+steps [.read,.read,.read,.read,.read,.jump,.write]⟩) (rows x B)
    (fun i => (z i).1) (fun i => Nat.add_le_add_right (z i).2 7)
  dsimp only [frame]
  rw [u,p]
  rw [show Index.bools.len = 2 from rfl] at t y
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add y t) 20 |>.trans (by omega)⟩

end Root

end
end FastLDMI.DTree
