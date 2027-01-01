import FastLDMI.Brook.Level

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


def patch (v : Axis V) (C : Finset V) (A B : Matrix V V K) := do
  let l ← collect v C
  let M ← tab v fun i => do
    let r ← read A i
    let b ← read B i
    Pulse.edit l r fun j _ => read b j
  ref (Matrix.of M)

theorem patch_val (v : Axis V) (C : Finset V) (A B : Matrix V V K) (i j : V) :
    (patch v C A B).val i j = if j ∈ C then B i j else A i j := by
  have k := Hunt.Code.order_collect v C
  simp only [patch,bind_val,tab_val,Pulse.read,ref_val,of_apply,edit_val k.nodup,k.mem]

theorem patch_le (v : Axis V) (C : Finset V) (A B : Matrix V V K) :
    (patch v C A B).time ≤ 100*(v.len+1)*(C.card+1) := by
  have z := Hunt.Code.order_collect v C
  rw [patch,bind_time,bind_time,ref_time]
  have a (i : V) : (do
      let r ← read A i
      let b ← read B i
      Pulse.edit (collect v C).val r fun j _ => read b j).time ≤
      8+(3+C.card*(3+16)) := by
    simp only [bind_time,Pulse.read]
    rw [← z.length]
    have y := edit_le (p:=fun j (_ : K) => read (B i) j) (n:=3) (fun _ _ => le_rfl) (collect v C).val (A i)
    simp only [Pulse.read] at y;omega
  have d := tab_le v a
  linarith only [d,collect_le v C,Nat.zero_le C.card,Nat.zero_le v.len,Nat.zero_le (v.len*C.card)]

def replace (v : Axis V) (C : Finset V) (A B : Matrix V V K) := do
  let l ← collect v C
  let Z ← Pulse.edit l A fun i _ => tab v fun j => cell B j i
  ref (Matrix.of Z)

theorem replace_val (v : Axis V) (C : Finset V) (A B : Matrix V V K) (i j : V) :
    (replace v C A B).val i j = if i ∈ C then B j i else A i j := by
  have k := Hunt.Code.order_collect v C
  simp only [replace,bind_val,ref_val,of_apply,edit_val k.nodup,k.mem]
  split <;> rfl

theorem replace_le (v : Axis V) (C : Finset V) (A B : Matrix V V K) :
    (replace v C A B).time ≤ 100*(v.len+1)*(C.card+1) := by
  rw [replace,bind_time,bind_time,ref_time]
  have a := edit_le (p:=fun i (_ : V → K) => tab v fun j => cell B j i)
    (fun _ _ => tab_le v (n:=7) fun _ => le_rfl) (collect v C).val A
  rw [(Hunt.Code.order_collect v C).length] at a
  linarith only [a,collect_le v C,Nat.zero_le C.card,Nat.zero_le v.len,Nat.zero_le (v.len*C.card)]


end
end FastLDMI.Atlas
