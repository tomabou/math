import FastLDMI.Platter.Contact

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
open Pulse MM.Schur Redo
variable {p : MM.Bank} {w : ℕ} {r : V ≃ Fin n}
    {Y' W : Badge.Info V K}

/-- Write the negated rows last. In particular each row outside the
class uses a scatter of length equal to the size of the class. -/
def scatter (v : Axis V) (a : Axis U) (e : U → V) (A : Matrix V V K) (Z : Matrix V U K) := do
  let c ← tab v fun i => do
    let x ← Pulse.read A i
    let y ← Pulse.read Z i
    Spoke.scatter a e x y
  let r ← fill a v fun j i => do
    let x ← cell Z i j
    fneg x
  let u ← Spoke.scatter a e c r
  ref (Matrix.of u)

theorem scatter_ok {Z : Matrix V U K} (d : Function.Injective e) (u : Update e A Z B)
    (v : Axis V) (a : Axis U) :
    (scatter v a e A Z).Ensures (· = B) (30*(v.len+1)*(a.len+1)+30*v.len*a.len) := by
  let f := fun i => do
    let x ← Pulse.read A i
    let y ← Pulse.read Z i
    Spoke.scatter a e x y
  let g := fun j i => do
    let x ← cell Z i j
    fneg x
  have l (i) : (f i).time ≤ 11+a.len*22 := by
    simp only [f,bind_time,Pulse.read]
    have := Spoke.scatter_le a e (A i) (Z i)
    omega
  have m := tab_le v l
  have n := fill_time a v (p:=g) (n:=10) (fun _ _ => le_rfl)
  have t := Spoke.scatter_ok a d (tab v f).val (fill a v g).val
  constructor
  · ext i j
    change (Spoke.scatter a e (tab v f).val (fill a v g).val).val i j = B i j
    by_cases h : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := h
      rw [t.1.1,u.row]
      rfl
    rw [t.1.2 i (not_exists.mp h)]
    have t' := Spoke.scatter_ok a d (A i) (Z i)
    change (Spoke.scatter a e (A i) (Z i)).val j = _
    by_cases y : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := y
      rw [t'.1.1,u.col]
    rw [t'.1.2 j (not_exists.mp y),u.rest i j (not_exists.mp h) (not_exists.mp y)]
  change (tab v f).time+1+((fill a v g).time+1+
    ((Spoke.scatter a e (tab v f).val (fill a v g).val).time+1+1)) ≤ _
  nlinarith only [m,n,t.2,Nat.zero_le v.len,Nat.zero_le a.len,Nat.zero_le (v.len*a.len)]

def pack (r : V ≃ Fin n) (e : Fin b → V) (A : Matrix V V K) :=
  fill (slots n) (slots b) fun i j => do
    let a ← ref r.symm
    let x ← Pulse.read a i
    let y ← Pulse.read e j
    cell A x y

def restore (v : Axis V) (r : V ≃ Fin n) (Z : Rect K n b) :=
  fill v (slots b) fun i j => do
    let x ← Pulse.read r i
    cell Z x j

theorem pack_ok (r : V ≃ Fin n) (e : Fin b → V) (A : Matrix V V K) :
    (pack r e A).Ensures (· = A.submatrix r.symm e) (6+n*(8+b*21)) := by
  refine ⟨rfl,?_⟩
  conv_rhs => rw [← slots_len n,← slots_len b]
  exact fill_time _ _ (n:=17) fun _ _ => le_rfl

theorem restore_ok (v : Axis V) (r : V ≃ Fin n) (Z : Rect K n b) :
    (restore v r Z).Ensures (· = Z.submatrix r id) (6+v.len*(8+b*15)) := by
  refine ⟨rfl,?_⟩
  conv_rhs => rw [← slots_len b]
  exact fill_time _ _ (n:=11) fun _ _ => le_rfl

end
end FastLDMI.Platter
