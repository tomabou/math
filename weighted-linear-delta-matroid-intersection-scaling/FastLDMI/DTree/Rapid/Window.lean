import FastLDMI.DTree.Rapid.Pass

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Arms.Dag MM Online Slots
namespace Rapid
variable {R : Type} [Fintype R] [DecidableEq R]
    {p : Online.Layout g T R} {d w : Finset I} {j : I} {l l₁ l₂ : List I}
    {g₀ : Kernels} {ε S T' C D U : ℝ} {m n k : ℕ}
    {c : Slots.Chart g T K R} {r r₁ r₂ : Replies g K}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {Z Z₁ Z₂ : LDMI.Mat (Slots T I R) K}

/-! # A principal subarray with a scalar accessor

A partial window refers to a mask and a single dense subarray. Reads
never recurse into earlier windows.
-/

inductive Window (V K : Type) where
  | full (A : LDMI.Mat V K)
  | partialAt (s : Finset V) (B : LDMI.Mat s K)

namespace Window

def read (u : Window V K) (i j : V) : Result K :=
  let x := match u with
    | .full A => A i j
    | .partialAt s B =>
      if t : i ∈ s then if e : j ∈ s then B ⟨i,t⟩ ⟨j,e⟩ else 0 else 0
  ⟨x,steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,
    .jump,.read,.read,.read,.read,.read,.write]⟩

def Agrees (W : Window V K) (s : Finset V) (A : LDMI.Mat V K) :=
  ∀ i ∈ s, ∀ j ∈ s, (W.read i j).value = A i j

omit [Fintype V] in
theorem smaller {W : Window V K} {A : LDMI.Mat V K} {s t : Finset V}
    (e : W.Agrees s A) (u : t ⊆ s) : W.Agrees t A :=
  fun i p j q => e i (u p) j (u q)

omit [Fintype V] in
theorem accepted (A : LDMI.Mat V K) (s : Finset V) :
    (partialAt s (clip s A)).Agrees s A := by
  intro i d j b
  simp [read,d,b,clip]

def fetch (W : Window V K) (s : Finset V) (v : Index s) :=
  v.table (fun i j => W.read i.val j.val)

omit [Fintype V] in
theorem fetch_ok {W : Window V K} {A : LDMI.Mat V K} {s : Finset V}
    (e : W.Agrees s A) (v : Index s) :
    (W.fetch s v).value = clip s A ∧ (W.fetch s v).cost ≤ 37*(v.len+1)^2 := by
  exact v.table_spec (fun i j => W.read i.val j.val) (clip s A)
    (fun i j => e _ i.property _ j.property) (k:=17) (fun _ _ => le_rfl)

end Window

variable {W : Window (Slots T I R) K}

def request (p : Online.Layout g T R) (j : I) (W : Window (Slots T I R) K) :=
  (p.rows j).fill 0 fun i =>
    let y := W.read (old T R j) (coordinates T I (p.lookup j) i)
    ⟨y.value,y.cost+steps [.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.jump,.write]⟩

omit [Fintype T] [Fintype R] [Fintype I] in
theorem request_ok (e : W.Agrees (sites p [j]) Z) :
    (request p j W).value = trial (p.lookup j) Z ∧
    (request p j W).cost ≤ 8+39*(p.rows j).len := by
  obtain ⟨a,_,b⟩ := sites_at p (show j ∈ [j] by simp)
  exact (p.rows j).fill_spec _ _ (trial (p.lookup j) Z)
    (fun i => e _ a _ (b i)) (n:=32) (fun _ => le_rfl)

end Rapid

end
end FastLDMI.DTree
