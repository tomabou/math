import FastLDMI.Global.Spoke.Probe

/-! # Closing the evaluator and the expansion program for the new branch -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}

    {Z : V → Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}

def prices (v : Axis V) (a : Axis U) (ind : V → U)
    (k : U) (q : U → ℤ) (l : ℤ) :=
  tab v fun i => do
    let j ← Pulse.read ind i
    let z ← Pulse.read q j
    let b ← equal a j k
    test b (fun _ => intAdd z l) (fun _ => intSub z l)

def heights (v : Axis V) (a : Axis U) (ind : V → U)
    (k : U) (r : U → ℕ) :=
  tab v fun i => do
    let j ← Pulse.read ind i
    let b ← equal a j k
    test b (fun _ => ref 0) (fun _ => Pulse.read r j)

def issue (v : Axis V) (a : Axis U) (e : U → V) (ind : V → U) (k : U)
    (m : V → V) (φ : V → K) (l₀ : ℤ) (l : List V) (Z : V → Cell V K)
    (op : Heavy.Machine U K) (p : Engine U K) := do
  let y ← project v Z Cell.matrix
  let z ← project v Z Cell.support
  let g ← gather a e φ
  let q ← ref op.price
  let r ← ref op.height
  let u ← prices v a ind k q l₀
  let w ← heights v a ind k r
  let f ← ref op.lookup
  mkCell u w (bundle a e k g p l y) (harvest a e ind f m z)

theorem issue_le (v : Axis V) (a : Axis U) (e : U → V) (ind : V → U) (k : U)
    (m : V → V) (φ : V → K) (l₀ : ℤ) (l : List V) (Z : V → Cell V K)
    (op : Heavy.Machine U K) (p : Engine U K) :
    (issue v a e ind k m φ l₀ l Z op p).time ≤ 40+v.len*56+a.len*11 := by
  have t : (prices v a ind k op.price l₀).time ≤ 4+v.len*21 := by
    apply tab_le v (n:=17);intro i
    simp only [bind_time,Pulse.read,equal,test_time,intAdd,intSub];split <;> decide
  have h : (heights v a ind k op.height).time ≤ 4+v.len*17 := by
    apply tab_le v (n:=13);intro i
    simp only [bind_time,Pulse.read,equal,test_time,ref_time];split <;> decide
  have := (project_ok v Z Cell.matrix).2
  have := (project_ok v Z Cell.support).2
  have := (gather_ok a e φ).2
  simp only [issue,mkCell,bind_time,ref_time,ref_val]
  omega

end
end FastLDMI.Global.Spoke
