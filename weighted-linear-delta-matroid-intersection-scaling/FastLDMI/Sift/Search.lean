import FastLDMI.Sift.Prior

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Sift
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {R : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w' : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}


def major (v : Axis V) (C : Finset V) (b : V → V) (i : V) := do
  let l ← collect v C
  Hunt.Code.largest v b l i

open Hunt.Code in
theorem major_ok (v : Axis V) (C : Finset V) (b : V → V) (i : V) :
    Largest b C (major v C b i).val ∧
    (major v C b i).time ≤ 90*(v.len+1) := by
  rw [major,bind_val,bind_time]
  exact ⟨largest_ok _ _ (order_collect ..) _,by
    have := largest_le v b (order_collect v C) i
    have := collect_le v C
    omega⟩

def testGroup (v : Axis V) (M a : ℕ) (C : Finset V) (b : V → V) (d : Decision V K)
    (h : V) := do
  let n ← countOn v C fun i => do
    let j ← read b i
    equal v j h
  let l ← read d.mode h
  let c ← Hunt.Code.sameKind K l .full
  let s ← lt M n
  let t ← plus n n
  let u ← lt a t
  let y ← Pulse.both s u
  Pulse.both c y

theorem testGroup_val (v : Axis V) (M a : ℕ) (C : Finset V)
    (x : Store V K) (d : Decision V K) (h : V) :
    (testGroup v M a C (rename x d) d h).val ↔ Huge M a C x d h := by
  simp only [testGroup,bind_val,countOn_val,Pulse.read,equal,decide_eq_true_eq,both_val,
    Hunt.Code.sameKind_val,Pulse.lt,plus,← two_mul]
  exact ⟨fun ⟨t,p,q⟩ => ⟨t,p,q⟩,fun e => ⟨e.full,e.big,e.half⟩⟩

theorem testGroup_le (v : Axis V) (M a : ℕ) (C : Finset V)
    (b : V → V) (d : Decision V K) (h : V) :
    (testGroup v M a C b d h).time ≤ 40*(v.len+1) := by
  exact (block (countOn_le _ _ (n:=7) (fun _ => le_rfl)) fun _ =>
    block (le_refl 3) fun _ => block (Hunt.Code.sameKind_le ..) fun _ =>
    block (le_refl 3) fun _ => block (le_refl 3) fun _ =>
    block (le_refl 3) fun _ => block (Grove.Code.both_time ..).le fun _ =>
    (Grove.Code.both_time ..).le).trans (by omega)


end
end FastLDMI.Sift
