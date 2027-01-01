import FastLDMI.GuardRows.Consumers
import FastLDMI.Window.Tiles.Matrix

/-! Build every dense tile before calling the capsule. -/

namespace FastLDMI.GuardRows
open LDMI Gliding Finset Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U K : Type}

variable [Field K] {k n : ℕ}

def tileCell (e : Fin k → V) (a : V ≃ Fin n) (x : V → Line V K) (d : ℕ)
    (i j : Fin k) : Result K :=
  if q : k*d+i.val < n then
    let p := read x (a.symm ⟨_,q⟩) (e j)
    ⟨p.val,p.time+14⟩
  else ⟨0,21⟩

theorem tileCell_eq (e : Fin k → V) (a : V ≃ Fin n) (x : V → Line V K) (d : ℕ) :
    tileCell e a x d = Tiles.cell e a (view x) d := by
  funext i j
  by_cases q : k*d+i.val < n
  · simp only [tileCell,dif_pos q,read_eq,Tiles.cell,Tiles.block,Matrix.of_apply]
    rfl
  · simp only [tileCell,dif_neg q,Tiles.cell,Tiles.block,Matrix.of_apply]
    rfl

def square (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
    (x : V → Line V K) (d : ℕ) :=
  DTree.Index.table (.ofAxis b) (tileCell e a x d)

theorem square_ok (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
    (x : V → Line V K) (d : ℕ) :
    (square b e a x d).value = Tiles.block e a (view x) d ∧
    (square b e a x d).cost ≤ 41*(k+1)^2 := by
  rw [square,tileCell_eq]
  have w := DTree.Index.table_spec (.ofAxis b) (Tiles.cell e a (view x) d)
    (Tiles.block e a (view x) d) (k:=21) (fun _ _ => rfl) (fun _ _ => le_rfl)
  rw [DTree.Index.length,Fintype.card_fin] at w
  exact w

def castBlock (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
    (x : V → Line V K) (c : Session.Capsule (Fin k) K) (d : ℕ) :
    Result (Matrix (Fin k) (Fin k) K) :=
  let A := square b e a x d
  let t := c A.value
  ⟨t.val,A.cost+t.time+10⟩

theorem castBlock_eq (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
    (x : V → Line V K) (c : Session.Capsule (Fin k) K) (d : ℕ) :
    castBlock b e a x c d = Tiles.castBlock b e a (view x) c d := by
  simp only [castBlock,square,tileCell_eq]
  rfl

def fill (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
    (x : V → Line V K) (c : Session.Capsule (Fin k) K) : ℕ → Result (Tiles.Buffer k K)
  | 0 => ⟨fun _ => none,3⟩
  | d+1 =>
    let p := fill b e a x c d
    let q := castBlock b e a x c d
    ⟨Function.update p.value d (some q.value),p.cost+q.cost+20⟩

theorem fill_eq (b : Axis (Fin k)) (e : Fin k → V) (a : V ≃ Fin n)
    (x : V → Line V K) (c : Session.Capsule (Fin k) K) (d : ℕ) :
    fill b e a x c d = Tiles.fill b e a (view x) c d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fill,Tiles.fill,castBlock_eq,ih]
    rfl

end
end FastLDMI.GuardRows
