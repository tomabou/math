import FastLDMI.Brook.Detect
import FastLDMI.Crag.Loops

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Brook
open Arms Polar Gale Coast Arms.TJ Shoal Crag Reef
open Global.Finder
noncomputable section

variable {U V K : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t H δ : Finset V} {Q : V → ℤ}
    {f g x y : V → K} {A : Site V K} {p u : V} {l : List V}
    {d : Axis V} {n c k j : ℕ} {i i' : Fin n} {P R L : List (Fin n)}
    {F : TF.Book V K n} {o : TJ.Extended.Reply V K}
    {ι : U → V} {π : V → U} {price : U → ℤ} {S : Slots U}
    {k₀ p₀ i₀ : U} {x₀ : U → K}
    {e₀ : Fen.Frame δ ι π} {y₀ : ∀ i, Q (ι i) = price i}
    {b₀ : Colors B univ Q} {a₀ : Mono A.zone Q A.normal}

variable {w : Built h q B A H δ m F o c}

variable [DecidableEq K]


def check (d : Axis V) (δ : Finset V) (m : V → V) (A : Site V K)
    (o : TJ.Extended.Reply V K) (i : Fin n) := do
  let l ← Pulse.ref o.omitColumn
  let b ← Pulse.read l i.val
  Pulse.test b (fun _ => Pulse.ref false) fun _ => do
    let e ← Crag.any d.indices (testAxis δ m A o i.val)
    Pulse.xor e true

theorem check_val (d : Axis V) (i : Fin n) :
    (check d δ m A o i).val = kept δ m A o i.val := by
  have x := Crag.any_iff (l:=d.indices) (f:=testAxis δ m A o i.val)
  simp only [d.contains,true_and,fun u => (tested δ m A o i.val u).1] at x
  apply Bool.eq_iff_iff.mpr
  simp only [check,Pulse.bind_val,Pulse.ref_val,Pulse.read,Pulse.test_val,
    kept_eq,Removed,Pulse.xor,decide_eq_true_eq,ne_eq,x]
  split <;> simp_all
  rw [Bool.eq_false_iff,ne_eq,x]
  simp

theorem check_le (d : Axis V) (i : Fin n) :
    (check d δ m A o i).time ≤ 20+d.len*69 := by
  have y := Crag.any_le (l:=d.indices) (fun j => (tested δ m A o i.val j).2)
  simp only [check,Pulse.bind_time,Pulse.test_time,Pulse.ref_time,Pulse.read,Pulse.xor]
  change _ ≤ 20+d.indices.length*69
  split <;> omega

/-- The loop over consecutive indices of the terminal engine is charged by
the per-iteration overhead of selected. -/
def choose (d : Axis V) (δ : Finset V) (m : V → V) (A : Site V K)
    (o : TJ.Extended.Reply V K) (n : ℕ) :=
  Crag.selected (List.finRange n) (check d δ m A o)

theorem choose_val : (choose d δ m A o n).val = series n δ m A o := by
  simp only [choose,Crag.selected_val,check_val,series]

theorem choose_le :
    (choose d δ m A o n).time ≤ 80*(n+1)*(d.len+1) := by
  refine (Crag.selected_le (f:=check d δ m A o) (l:=List.finRange n) (check_le d)).trans ?_
  rw [List.length_finRange];ring_nf;omega


end
end FastLDMI.Brook
