import FastLDMI.Atlas.Deck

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

variable {p₀ : Engine V K}
open Rack Redo
variable {g : Guide V} {I : Finset V}


def sectionRows (I : Finset V) (A H : Matrix V V K) :=
  Matrix.of fun i => if i ∈ I then (A*H) i else A i

def gather (v : Axis V) (g : Guide V) (A : Matrix V V K) :=
  fill v (slots g.len) fun i j => do
    let a ← read g.keys j
    cell A a i

theorem gather_val (v : Axis V) (g : Guide V) (A : Matrix V V K) :
    (gather v g A).valᵀ = A.submatrix g.keys id := rfl

theorem gather_le (v : Axis V) (g : Guide V) (A : Matrix V V K) :
    (gather v g A).time ≤ 6+v.len*(8+g.len*15) :=
  (fill_time v (slots g.len) (n:=11) (fun _ _ => le_rfl)).trans (by rw [slots_len])

def fetch (g : Guide V) (B : Matrix (Fin g.len) V K) (A : Matrix V V K) (i : V) := do
  let a ← read g.slot i
  let c ← Pulse.restrict g.len a.val
  Pulse.cases c (fun _ => read A i) (fun j => read B j)

def pour (v : Axis V) (g : Guide V) (A : Matrix V V K) (Z : Matrix V (Fin g.len) K) := do
  let B ← Pulse.flip v (slots g.len) Z
  let C ← tab v (fetch g B A)
  ref (Matrix.of C)

theorem pour_val (v : Axis V) (d : Lists g I)
    {Z : Matrix V (Fin g.len) K} (e : Zᵀ = A.submatrix g.keys id * H) :
    (pour v g A Z).val = sectionRows I A H := by
  ext i j
  simp only [pour,sectionRows,bind_val,flip_val,ref_val,tab_val,of_apply,fetch,Pulse.read,
    restrict_val,e]
  by_cases h : i ∈ I
  · rw [if_pos h]
    obtain ⟨u,s,rfl⟩ := d.good i h
    rw [s,Fin.val_castSucc,dif_pos u.isLt]
    rfl
  · rw [if_neg h,d.missing i h,Fin.val_last,dif_neg (lt_irrefl _)]
    rfl

theorem pour_le (v : Axis V) (g : Guide V) (A : Matrix V V K) (Z : Matrix V (Fin g.len) K) :
    (pour v g A Z).time ≤ 100*(v.len+1)*(g.len+1) := by
  have t (B : Matrix (Fin g.len) V K) (i : V) :
      (fetch g B A i).time ≤ 18 := by
    simp only [fetch,bind_time,Pulse.read,restrict_time]
    cases (Pulse.restrict g.len (g.slot i).val).val <;> rfl
  have d := Pulse.flip_time v (slots g.len) Z
  rw [slots_len] at d
  exact (block d fun B => block (tab_le v (t B)) fun _ => le_refl 1).trans
    (by linarith [Nat.zero_le (v.len*g.len)])


end
end FastLDMI.Atlas
