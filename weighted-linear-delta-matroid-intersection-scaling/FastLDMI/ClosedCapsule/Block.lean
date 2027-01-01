import FastLDMI.ClosedCapsule.Motion
import FastLDMI.ClosedCapsule.Interpreter
import FastLDMI.Window.Tiles.Top

/-! Applying a saved descriptor to the exact square block just tabulated. The same stored code is used for every tile. No matrix callback is accepted. -/

namespace FastLDMI.ClosedCapsule
open LDMI Gliding Arbor Numeric Numeric.Dispatch Distance
open Gliding.Queue
open scoped Matrix
noncomputable section

variable {V T I K W : Type}
variable [Field K] {k n : ℕ}

def castBlock (b : Axis (Fin k)) (β : MM.Bank) (e : Fin k → V) (a : V ≃ Fin n)
    (B : Matrix V V K) (p : Saved (Fin k) K) (r : ℕ) :
    MM.Result (Matrix (Fin k) (Fin k) K) :=
  let X := DTree.Index.table (.ofAxis b) (Tiles.cell e a B r)
  let t := compute b β p.pos p.body X.value
  ⟨t.value,X.cost+t.cost+10⟩

theorem castBlock_eq (b : Axis (Fin k)) (β : MM.Bank) (e : Fin k → V) (a : V ≃ Fin n)
    (B : Matrix V V K) (p : Saved (Fin k) K) (r : ℕ) :
    castBlock b β e a B p r = Tiles.castBlock b e a B (saved b β p) r := by
  simp only [castBlock,Tiles.castBlock,saved,compute_eq,paid]
  rfl

def fill (b : Axis (Fin k)) (β : MM.Bank) (e : Fin k → V) (a : V ≃ Fin n)
    (B : Matrix V V K) (p : Saved (Fin k) K) : ℕ → MM.Result (Tiles.Buffer k K)
  | 0 => ⟨fun _ => none,3⟩
  | d+1 =>
    let z := fill b β e a B p d
    let q := castBlock b β e a B p d
    ⟨Function.update z.value d (some q.value),z.cost+q.cost+20⟩

theorem fill_eq (b : Axis (Fin k)) (β : MM.Bank) (e : Fin k → V) (a : V ≃ Fin n)
    (B : Matrix V V K) (p : Saved (Fin k) K) (d : ℕ) :
    fill b β e a B p d = Tiles.fill b e a B (saved b β p) d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fill,Tiles.fill,ih,castBlock_eq]
    rfl

variable [DecidableEq V]

def matrix (v : Axis V) (b : Axis (Fin k)) (β : MM.Bank) (h : 0 < k)
    (e : Fin k → V) (g : V → Fin k) (C : Finset V) (B Y : Matrix V V K)
    (p : Saved (Fin k) K) : MM.Result (Matrix V V K) :=
  let i := DTree.Index.ofAxis v
  let m := Boxes.number i
  let u := i.axisCode
  let w := fill b β e u.value B p (m.value/k+1)
  let r := Tiles.merge v b u.value h w.value e g C B Y
  ⟨r.value,m.cost+u.cost+w.cost+r.cost+30⟩

theorem matrix_eq (v : Axis V) (b : Axis (Fin k)) (β : MM.Bank) (h : 0 < k)
    (e : Fin k → V) (g : V → Fin k) (C : Finset V) (B Y : Matrix V V K)
    (p : Saved (Fin k) K) :
    matrix v b β h e g C B Y p = Tiles.matrix v b h e g C B Y (saved b β p) := by
  rw [matrix,Tiles.matrix,fill_eq]
  rfl

def weld (v : Axis V) (b : Axis (Fin k)) (β : MM.Bank) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K) (p : Saved (Fin k) K) :
    MM.Result (Store V K) :=
  let m := Tiles.overlay v C x.m y.m
  let q := Tiles.overlay v C x.q y.q
  let a := Tiles.overlay v C x.nodes y.nodes
  let z := matrix v b β h e g C x.B y.B p
  ⟨⟨⟨m.value,q.value,z.value⟩,a.value⟩,m.cost+q.cost+a.cost+z.cost+50⟩

theorem weld_eq (v : Axis V) (b : Axis (Fin k)) (β : MM.Bank) (h : 0 < k) (e : Fin k → V)
    (g : V → Fin k) (C : Finset V) (x y : Store V K) (p : Saved (Fin k) K) :
    weld v b β h e g C x y p = Tiles.weld v b h e g C x y (saved b β p) := by
  rw [weld,Tiles.weld,matrix_eq]
  rfl

end
end FastLDMI.ClosedCapsule
