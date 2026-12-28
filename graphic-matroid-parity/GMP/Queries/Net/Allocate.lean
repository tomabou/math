import GMP.Queries.Net.Search

/-!
# Initializing all layers

The leaf allocation pays for the comparison tags. At each other
layer it suffices to initialize the local order and the current
representatives. The journals start empty.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic
open Keys (Label)

abbrev Params := Settings × ℕ

variable {A B Y : Type}

def birth (b : A) (sub : Params → Run B) (w : Params) :
    Run (Stage A (Track A) B) :=
  Cost.bind (create b w.1) fun u =>
  Cost.bind (track b w.1.1.1) fun m =>
  Cost.bind (Cost.mul w.1.1.2.2 w.1.1.2.1) fun p =>
  let z := frame sub ((u,m),((w.1.1.1,w.1.1.2.1,p),w.1.2),w.2)
  ((z.1.1.1,z.1.1.2,z.1.2),z.2)

def init : (d : ℕ) → {A : Type} → Keys.Test (Label d A) Y → A → Params → Run (Network d A)
  | 0, _, t, b, w => make t b (w.1.1.1,w.2)
  | d+1, _, t, b, w => birth b (init d t (b,b)) w

def pad : (d : ℕ) → {A : Type} → A → Label d A
  | 0, _, b => b
  | d+1, _, b => pad d (b,b)

theorem birth_checked {sub : Params → Run B} (a : Scalar Keys.Bit A)
    (b : A) (q : Checked Keys.Bit sub) : Checked Keys.Bit (birth b sub) := by
  certify_cost [create_checked a b,track_checked a b]

variable {M N F h d j : ℕ} {rate : ℕ → ℕ} {t : Keys.Test (Label d A) Y}

theorem init_checked (a : Scalar Keys.Bit A) (w : Keys.Index.Works (viewTest t) rate)
    (b : A) : Checked Keys.Bit (init d t b) := by
  induction d generalizing A with
  | zero =>
    exact Checked.input (p := fun w : Params => (w.1.1.1,w.2)) (by certify_cost) (make_checked w a b)
  | succ d ih => exact birth_checked a b (ih (.pair a a) w (b,b))

theorem init_spec (w : Keys.Index.Works (viewTest t) rate) (b : A) (M F N h j : ℕ) :
    let z := init d t b (((M,F,F^j),N),h)
    Valid M F N h d t j (empty d) z.1 0 ∧
    z.2 ≤ (M+1)*(rate h+3)+d*(22+17*M+11*(N*F)) := by
  induction d generalizing A j with
  | zero =>
    simp only [Nat.zero_mul,Nat.add_zero]
    exact make_spec w b M h
  | succ d ih =>
    have tail := ih w (b,b) (j+1)
    have e := track_spec M b
    simp only [init,Valid,empty,birth,Cost.bind,frame,Cost.mul,← pow_succ]
    constructor
    · have ht : tips F j N ([] : List (Row A)) = 0 := by
        simpa [tips,GroupBy.gather,GroupBy.part,heads] using
          GroupBy.all_empty (T := Row A) (N*F)
      have hv : next F j N ([] : List (Row A)) = 0 := by
        simpa [next,GroupBy.gather,GroupBy.part] using
          GroupBy.all_empty (T := Row (A × A)) (N*F)
      refine ⟨[],rfl,create_own b,?_,?_⟩
      · rw [ht]; exact e.1
      · rw [hv]; exact tail.1
    · rw [create_cost,e.2,Nat.succ_mul d]
      have := tail.2
      omega

end GMP.Queries.Net
