import FastLDMI.Global.Spoke.Fit

/-! # Directed entries of the heavy star from real side columns -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}

def entry (a : Axis U) (s : Slots U) (q : U → ℤ) (i j : U) (x : K) := do
  let m ← ref s.hub
  let h ← Pulse.read m i
  let k ← Pulse.read m j
  let b ← equal a h k
  test b (fun _ => ref 0) fun _ => do
    let t ← Pulse.read q i
    let r ← Pulse.read q j
    let y ← intAdd t r
    let c ← intEq y 0
    test c (fun _ => fneg x) (fun _ => ref 0)

theorem entry_time (a : Axis U) (s : Slots U) (q : U → ℤ) (i j : U) (x : K) :
    (entry a s q i j x).time ≤ 40 := by
  simp only [entry,bind_time,ref_time,Pulse.read,equal,test_time,intEq,intAdd,fneg]
  split_ifs <;> decide

def along (a : Axis U) (s : Slots U) (q : U → ℤ) (i j : U) (ρ : U → W) (y : W → K) := do
  let r ← Pulse.read ρ i
  let x ← Pulse.read y r
  entry a s q i j x

def across (a : Axis U) (s : Slots U) (q : U → ℤ) (j : U) (ρ : U → W) (y : W → K) :=
  tab a fun i => do
    let r ← Pulse.read ρ i
    let x ← Pulse.read y r
    let z ← fneg x
    entry a s q j i z

theorem along_time (a : Axis U) (s : Slots U) (q : U → ℤ) (i j : U)
    (ρ : U → W) (y : W → K) :
    (along a s q i j ρ y).time ≤ 48 := by
  unfold along; simp only [bind_time,bind_val,Pulse.read]
  exact Nat.add_le_add_left (Nat.add_le_add_left (entry_time ..) _) _

theorem across_time (a : Axis U) (s : Slots U) (q : U → ℤ) (j : U)
    (ρ : U → W) (y : W → K) :
    (across a s q j ρ y).time ≤ 4+a.len*55 :=
  tab_le _ (n:=51) fun _ =>
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (entry_time ..) _) _) _

def Visible (C : Finset V) (ι : V → W) (F : Matrix W V K) (X : Info V K) :=
  ∀ i ∈ C, F (ι i) = X.physical i

def packets (P : Input V K) (F : Matrix W V K) (ι : V → W) (e : U → V) (d : List U) :=
  d.map fun j => (Tape.table F P.mat).col (ι (e j))

theorem Visible.visible (r : Visible C ι F' X) (a : i ∈ C) (b : j ∈ C) :
    Tape.table F' B (ι i) (ι j) = Tape.table X.physical B i j := by
  unfold Tape.table
  simp only [mul_apply,transpose_apply,r _ a,r _ b]

theorem alt_table (a : Alt B) (F : Matrix W V K) : Alt (Tape.table F B) := by
  rw [Tape.table,Matrix.mul_assoc,← gram_eq]
  exact gram_alt _ a

variable (ct : Surface P (inside C) x L) (sc : Span (inside C) e)
    (fr : Badge.Frame X x e s) (rd : Badge.Ready P (inside C) x L X)
    (vs : Visible C ι F' X)
include ct sc fr rd vs

theorem entry_ok (a : Axis U) (i j : U) :
    (entry a s (X.price ∘ e) i j (Tape.table F' P.mat (ι (e i)) (ι (e j)))).val
      = X.contact x e i j := by
  rw [vs.visible (sc.mem i) (sc.mem j),Info.contact,rd.contact ct sc,tight_apply]
  have w : s.hub i = s.hub j ↔ x.m (e i) = x.m (e j) := by rw [← fr.hub,← fr.hub,sc.inj.eq_iff]
  simp only [entry,bind_val,ref_val,Pulse.read,equal,test_val,decide_eq_true_eq,
    intAdd,intEq,fneg,masked,of_apply,submatrix_apply,w,Function.comp_apply]
  split_ifs <;> rfl

theorem along_ok (a : Axis U) (i j : U) :
    (along a s (X.price ∘ e) i j (ι ∘ e) ((Tape.table F' P.mat).col (ι (e j)))).val
      = X.contact x e i j := entry_ok ct sc fr rd vs _ _ _

theorem across_ok (a : Axis U) (alt : Alt P.mat) (j : U) :
    (across a s (X.price ∘ e) j (ι ∘ e) ((Tape.table F' P.mat).col (ι (e j)))).val
      = X.contact x e j := by
  funext i
  rw [← entry_ok ct sc fr rd vs a j i,(alt_table alt F').skew]
  rfl

end
end FastLDMI.Global.Clay
