import Rank2.Forest.Scalar

/-! Search over scalar observations on the current path. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.PathCode
open Rank2.Internal Code Run

variable {K : Type} [Field K] [DecidableEq K] {A : Wire}
    {m l w w' u v : ℕ} {g : Gauge K} {x : A K}

abbrev Reader (A : Wire) (m : ℕ) := Fin 2 → Code (Both A (Vertex m)) Scalar

def ReadsRow (g : Gauge K) (p : Reader A m) (x : A K) (a : Left m K)
    (w u : ℕ) := ∀ i j, Gives g (p j) (x,i) (a () (i,j)) w u

def equalRow (p q : Reader A m) : Test A m :=
  bothTrue (isZero (.sub (p 0) (q 0))) (isZero (.sub (p 1) (q 1)))

variable {p q : Reader A m} {a e : Left m K} {B : Support m} (T : Tree B)
    {i : Fin m}

omit [Field K] [DecidableEq K] in
theorem row_eq_iff (a e : Left m K) (i : Fin m) :
    row a i = row e i ↔ a () (i,0) = e () (i,0) ∧ a () (i,1) = e () (i,1) := by
  constructor
  · intro h
    exact ⟨congrArg (fun M : Cov K => M () 0) h,congrArg (fun M : Cov K => M () 1) h⟩
  · rintro ⟨h0,h1⟩
    ext u j
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact h0
    · exact h1

theorem equalRow_meets (hp : ReadsRow g p x a w u) (hq : ReadsRow g q x e w' v) (i : Fin m) :
    Meets ((equalRow p q).run (height g) (x,i)) (decide (row a i = row e i))
      (2*(w+w')+6) (u+v+3) := by
  have h := bothTrue_meets ((hp i 0).sub (hq i 0)).test ((hp i 1).sub (hq i 1)).test
  have he : (decide (a () (i,0) - e () (i,0) = 0) &&
        decide (a () (i,1) - e () (i,1) = 0)) = decide (row a i = row e i) := by
    simp [sub_eq_zero,row_eq_iff]
  rw [he] at h
  exact h.weaken (by omega) (max_self _).le

def inspect (l : ℕ) (p q : Reader A m) :=
  seek (l := l) (equalRow p q) l le_rfl

theorem inspect_meets (hp : ReadsRow g p x a w u) (hq : ReadsRow g q x e w' v)
    (i : Fin m) (l : ℕ) :
    Meets ((inspect l p q).run (height g) (state T x l i))
      (T.locate (fun j => row a j = row e j) l i)
      (l*(2*(w+w')+10)) (u+v+3) :=
  seek_meets T i l le_rfl (P := fun j => row a j = row e j) (equalRow_meets hp hq)

/-- Given disagreeing observations and an agreeing predicted root, return
one child where either its one-point test or its edge test fails. -/
theorem inspect_failure {b : Right m K} {C : Mid m K} {z : K}
    (ho : T.Oriented C b) (hb : Live B b)
    (hp : ReadsRow g p x a w u) (hq : ReadsRow g q x e w' v)
    (he : ∀ j, B j = true → row e j = z • row (T.predicted C b) j)
    (hi : B i = true) (hr : row a T.root = row e T.root)
    (hn : row a i ≠ row e i) (hl : m ≤ 2^l) :
    ∃ j, Meets ((inspect l p q).run (height g) (state T x l i))
      j (l*(2*(w+w')+10)) (u+v+3) ∧
      B j = true ∧ j ≠ T.root ∧
      (direct a b j ≠ 0 ∨ mixed a C b (T.parent j) j ≠ 0) := by
  refine ⟨_,inspect_meets T hp hq i l,?_⟩
  exact ho.locate_failure hb (x := z) (P := fun j => row a j = row e j)
    (fun j hj => by rw [he j hj]) hr hi hn hl

end Rank2.Forest.PathCode
