import Mathlib.Data.List.ProdSigma
import Rank2.Dense.Algebra
import Rank2.Forest.Scalar

/-! Entry programs for a block and its first scalar Schur complement.
The exact same expressions are used to scan for the second pivot and
to write the two columns and the two rows of the factors. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Dense
open Matrix Run Code
variable {n p m w b : ℕ} {K : Type} [Field K]

open Forest Large
variable [DecidableEq K] {g : Gauge K} {A B : Block n p K}

abbrev Lookup (n p : ℕ) := Fin n → Fin p → Code (Rect n p) Scalar

def initial (n p : ℕ) : Lookup n p := get .arg

def left (f : Lookup n p) : Corner n p → Fin n → Code (Rect n p) Scalar
  | none, _ => .lit false
  | some z, i => f i z.2

def right (f : Lookup n p) : Corner n p → Fin p → Code (Rect n p) Scalar
  | none, _ => .lit false
  | some z, j => .divide (f z.1 j) (f z.1 z.2)

def reduced (d : Corner n p) : Lookup n p :=
  let f := initial n p
  fun i j => .sub (f i j) (.mul (left f d i) (right f d j))

def Serves (g : Gauge K) (A B : Block n p K) (f : Lookup n p) (w b : ℕ) : Prop :=
  ∀ i j, Gives g (f i j) A (B i j) w b

theorem basic (hA : Small g b A) :
    Serves g A A (initial n p) 4 (b+2) :=
  fun i j => ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,(hA i j).trans (Nat.le_add_right ..)⟩

variable {f : Lookup n p}

theorem Serves.left_ok (hf : Serves g A B f w b) (d : Corner n p) (i : Fin n) :
    Gives g (left f d i) A (column B d i) (w+1) (b+2) := by
  cases d with
  | none => exact (Gives.zero (A := Rect n p) g A).weaken (by omega) (by omega)
  | some z => exact (hf i z.2).weaken (by omega) (by omega)

theorem Serves.right_ok (hf : Serves g A B f w b) (d : Corner n p) (j : Fin p) :
    Gives g (right f d j) A (row B d j) (w+(w+2)) (b+b+2) := by
  cases d with
  | none => exact (Gives.zero (A := Rect n p) g A).weaken (by omega) (by omega)
  | some z => exact (hf z.1 j).divide (hf z.1 z.2)

theorem second (hA : Small g b A) (d : Corner n p) :
    Serves g A (rest A d) (reduced d) 21 (4*b+17) := by
  have hp := basic hA
  intro i j
  exact ((hp i j).sub ((hp.left_ok d i).mul (hp.right_ok d j))).weaken
    (by decide) (by omega)

abbrev Follow (n p : ℕ) (W : Wire) := Corner n p → Code (Rect n p) W

variable {W : Wire}

def order (n p : ℕ) : List (Fin n × Fin p) :=
  (List.finRange n) ×ˢ (List.finRange p)

theorem order_length (n p : ℕ) : (order n p).length = n*p := by
  simp [order,List.length_product]

def tryNext (f : Lookup n p) (k : Follow n p W) :
    List (Fin n × Fin p) → Code (Rect n p) W
  | [] => k none
  | z::l => .cond (.isZero (f z.1 z.2)) (tryNext f k l) (k (some z))

def find (f : Lookup n p) (k : Follow n p W) :=
  tryNext f k (order n p)

def Next (g : Gauge K) (A : Block n p K) (f : Lookup n p)
    (l : List (Fin n × Fin p)) (d : Corner n p) (w b : ℕ) :=
  ∀ {W : Wire} (k : Follow n p W) {y : W K} {t c : ℕ},
    Meets ((k d).run (height g) A) y t c →
    Meets ((tryNext f k l).run (height g) A) y (w+t) (max b c)

theorem Serves.tryNext_ok (hf : Serves g A B f w b) (l : List (Fin n × Fin p)) :
    ∃ d, Flow.Hit (fun z => z ∈ l ∧ B z.1 z.2 ≠ 0) d ∧
      Next g A f l d (l.length * (w+2)) b := by
  induction l with
  | nil =>
    refine ⟨none,fun _ h => List.not_mem_nil h.1,?_⟩
    intro W k y t c h
    exact h.weaken (Nat.le_add_left ..) (le_max_right ..)
  | cons z l ih =>
    have he := Tests.zero (hf z.1 z.2).meets
    rw [List.length_cons,Nat.succ_mul]
    by_cases hz : B z.1 z.2 = 0
    · obtain ⟨d,hd,hh⟩ := ih
      refine ⟨d,?_,?_⟩
      · cases d with
        | none =>
          intro i hi
          rcases List.mem_cons.mp hi.1 with rfl|h
          · exact hi.2 hz
          exact hd i ⟨h,hi.2⟩
        | some i => exact ⟨List.mem_cons_of_mem z hd.1,hd.2⟩
      intro W k y t c h
      rw [tryNext]
      exact (cond_meets (p:=tryNext f k l) (q:=k (some z)) (he.yes hz)
        (hh k h)).weaken (by omega) (by omega)
    refine ⟨some z,⟨List.mem_cons_self,hz⟩,?_⟩
    intro W k y t c h
    rw [tryNext]
    exact (cond_meets (p:=tryNext f k l) (q:=k (some z)) (he.no hz)
      h).weaken (by omega) le_rfl

theorem Serves.find_ok (hf : Serves g A B f w b) :
    ∃ d, Found B d ∧ Next g A f (order n p) d (n*p*(w+2)) b := by
  obtain ⟨d,hd,hw⟩ := hf.tryNext_ok (order n p)
  refine ⟨d,?_,?_⟩
  · have hm (z : Fin n × Fin p) : z ∈ order n p := by
      rcases z with ⟨i,j⟩
      simp [order]
    simpa only [Found,hm,true_and] using hd
  · rw [order_length] at hw
    exact hw

end Rank2.Audit.Dense
