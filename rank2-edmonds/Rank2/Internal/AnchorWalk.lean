import Rank2.Internal.AnchorList

/-! Storing the live representative returned at a coordinate and
then reading that table to normalize the corresponding weight. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Keys.Locate
open Matrix Run Code Polynomial Internal Local Large Large.Flow
variable {m n w h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {g : Gauge K} {p : Fin n → K} {f : Fin n → Fin n}
  {R : Route m} {i j : Line m} {L : List (Line m)}
  {s : Line m → Option (Line m)}


abbrev Query (m n : ℕ) := Line m → Flow (Node n) (Node n) (Option (Line m))

def record (e : Line m ≃ Fin n) (Y : Route m) (i : Line m) :
    Option (Line m) → Flow (Tape m n) (Tape m n) (Route m)
  | none => ret Y
  | some j => exec (write e i j) (attach Y i j)

def walk (e : Line m ≃ Fin n) (Q : Query m n) :
    List (Line m) → Flow (Tape m n) (Tape m n) (Route m)
  | [] => ret (empty m)
  | i::l => (walk e Q l).bind fun Y =>
      ((Q i).left (TableOf m n)).bind (record e Y i)

variable {Q : Query m n} {x : Node n K}

theorem walk_ok (e : Line m ≃ Fin n)
    (hq : ∀ i, Holds (Q i) (height g) x x (s i) w 0) (L : List (Line m)) :
    Holds (walk e Q L) (height g) (x,contents e (empty m))
      (x,contents e (atList s L)) (atList s L) ((w+3)*L.length) 0 := by
  induction L with
  | nil => rw [walk,nil,List.length_nil,Nat.mul_zero]; exact ret_spec ..
  | cons i l ih =>
    have ht := (hq i).left (C:=TableOf m n) (contents e (atList s l))
    rw [walk,List.length_cons]
    cases he : s i with
    | none =>
      rw [he] at ht
      rw [inactive he]
      have hu := ht.bind (f:=record e (atList s l) i)
        (ret_spec (atList s l) (height g) (A:=Tape m n) (x,contents e (atList s l)))
      exact (ih.bind hu).weaken (by rw [Nat.mul_succ];omega) le_rfl
    | some j =>
      rw [he] at ht
      rw [live he]
      have hu := ht.bind (f:=record e (atList s l) i)
        (exec_spec (write_ok e g x (atList s l) i j) _)
      exact (ih.bind hu).weaken (by rw [Nat.mul_succ]) le_rfl

def finish (e : Line m ≃ Fin n) : Code (Tape m n) (Flat.Weights m) :=
  .tab fun i => .divide (.atIdx (.seq .fst .fst) (e i))
    (.read (.seq .fst .fst) (.atIdx .snd i))

theorem finish_ok (e : Line m ≃ Fin n) (hp : Stage.Bounded g h p)
    (f : Fin n → Fin n) (Y : Route m) :
    Cost g (finish e) ((p,f),contents e Y) (normalize Y (p ∘ e)).wt
      (9*(2*m)) (h+h+3) := by
  have hx : Low g h (Node n) (p,f) := ⟨hp,fun _ => trivial⟩
  have hy : Low g h (TableOf m n) (contents e Y) := fun _ => trivial
  have hu := (Cost.fst hx (D:=TableOf m n) (contents e Y)).left
  have hv := Cost.snd (A:=Node n) (p,f) hy
  have ht := Cost.table fun i => (hu.get (e i)).divide (hu.read (hv.get i))
  exact ht.weaken (by simp [Line];omega) (by omega)

end Rank2.Keys.Locate
