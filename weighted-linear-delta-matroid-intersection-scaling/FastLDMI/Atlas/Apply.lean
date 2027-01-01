import FastLDMI.Atlas.Patch

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Atlas
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N G H Z X Y : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
open Pulse Rise Crest
variable {R β c : ℕ} {v : Axis V} {T : MM.Seed} {r : List (Event V K)}
   {F : V → V → Pulse K} {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
   {x₀ y₀ : Matrix V V K × Matrix V V K}
   {l₀ : List (Current.Entry V K)} {fast : Bool} {J : Finset V}
variable [DecidableEq K]



abbrev Ink (V K : Type) := Matrix V V K × Matrix V V K
abbrev Engine (V K : Type) := (V → V → Pulse K) → Pulse (Matrix V V K)

def Sends (C : Finset V) (H : Matrix V V K) (k : ℕ) (p : Engine V K) :=
  Stays C H ∧ ∀ (A : Matrix V V K) (o : V → V → Pulse K),
    (∀ i j, j ∈ C → (o i j).val = A i j ∧ (o i j).time ≤ 200) →
      (p o).Ensures (fun B => External.Same C B (A * H)) k

variable {p₀ : Engine V K}

def post (v : Axis V) (C : Finset V) (p : Engine V K) (A : Matrix V V K) := do
  let B ← p (cell A)
  patch v C A B

def pre (v : Axis V) (C : Finset V) (p : Engine V K) (A : Matrix V V K) := do
  let B ← p (fun i j => cell A j i)
  replace v C A B

def partFee (v : Axis V) (C : Finset V) (k : ℕ) := k+1+100*(v.len+1)*(C.card+1)

theorem post_ok (s : Sends C H k p₀) (v : Axis V) (A : Matrix V V K) :
    (post v C p₀ A).Ensures (fun B => B = A*H) (partFee v C k) := by
  unfold post partFee
  apply (s.2 A (cell A) (fun _ _ _ => ⟨rfl,by rw [cell_time];decide⟩)).then_do
  intro B r
  refine ⟨?_,patch_le ..⟩
  ext i j
  rw [patch_val]
  split
  · exact r _ _ (by assumption)
  exact (on_right s.1 (by assumption) A i).symm

theorem pre_ok (s : Sends C H k p₀) (v : Axis V) (A : Matrix V V K) :
    (pre v C p₀ A).Ensures (fun B => B = Hᵀ*A) (partFee v C k) := by
  unfold pre partFee
  apply (s.2 Aᵀ (fun i j => cell A j i)
    (fun _ _ _ => ⟨rfl,by rw [cell_time];decide⟩)).then_do
  intro B r
  refine ⟨?_,replace_le ..⟩
  ext i j
  rw [replace_val,← transpose_transpose A,← transpose_mul,transpose_apply]
  split
  · exact r _ _ (by assumption)
  exact (on_right s.1 (by assumption) Aᵀ j).symm


end
end FastLDMI.Atlas
