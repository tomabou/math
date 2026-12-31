import Rank2.Internal.Tableau
import Mathlib.Algebra.BigOperators.Fin
import Rank2.Internal.Scan
import Rank2.Internal.Sites

/-! Grid search on a fixed set of slots. The determinant is always
tested before accepting a scalar transfer. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Frag
open Pencil Transfer

variable {A : Wire} {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : Left m K} {B : Mid m K} {b : Right m K} {x : A K} {v : Fin m → K}

def scaleF (p : Code A (Point m)) : Form A (Line m) (Line m) :=
  diag fun q => p.atIdx q.1

theorem ev_scaleF (p : Code A (Point m)) (x : A K) :
    ev (scaleF p) x = scales (val p x) := by rw [scaleF,ev_diag]; rfl

omit [DecidableEq K] in
theorem single_zero (L : Matrix Unit Unit K) : L () () = 0 ↔ L = 0 := by
  constructor
  · intro h; ext i j; cases i; cases j; exact h
  · intro h; rw [h]; rfl

namespace Tableau
variable {e : Tableau A m} {p : Code A (Point m)}

def movingF (e : Tableau A m) (p : Code A (Point m)) :=
  minus identity (times e.mid (scaleF p))

def transferF (e : Tableau A m) (p : Code A (Point m)) : Code A Scalar :=
  only (times (times e.lhs (times (scaleF p) (inverse (e.movingF p)))) e.rhs)

def witnessTest (e : Tableau A m) (p : Code A (Point m)) : Code A Flag :=
  both (opposite (.isZero (determinant (e.movingF p)))) (opposite (.isZero (e.transferF p)))

theorem Models.moving (he : e.Models x a B b) (hv : val p x = v) :
    ev (e.movingF p) x = 1-B*scales v := by
  rw [movingF,ev_minus,ev_identity,ev_times,he.mid,ev_scaleF,hv]

theorem Models.transfer (he : e.Models x a B b) (hv : val p x = v) :
    val (e.transferF p) x = (a * res B (scales v) * b) () () := by
  rw [transferF,val_only,ev_times,ev_times,ev_times,he.lhs,he.rhs,ev_scaleF,hv,
    ev_inverse,he.moving hv,res]

theorem Models.witness (he : e.Models x a B b) (hv : val p x = v) :
    val (e.witnessTest p) x = true ↔ Witness a B b v := by
  rw [witnessTest,val_both,val_opposite,val_opposite,val_isZero,val_isZero,
    decide_eq_true_eq,decide_eq_true_eq,val_determinant,he.moving hv,he.transfer hv,single_zero,
    Witness,regular,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

end Tableau

/-- The grid search is instantiated only at bounded site counts. -/
instance gridNumber (m n : ℕ) : Online.Numbered (Fin m → Fin n) :=
  ⟨n^m,finFunctionFinEquiv⟩

abbrev Six (m : ℕ) := Both (Point 6) (Instance m)

def candidate (c : Fin m → Fin 6) : Code (Six m) (Point m) :=
  .tab fun i => .atIdx .fst (c i)

def accepts (c : Fin m → Fin 6) : Code (Six m) Flag :=
  (Tableau.extract .snd).witnessTest (candidate c)

def choose (m : ℕ) : Code (Six m) (Point m) :=
  seek accepts candidate (.tab fun _ => .lit false)

theorem accepts_iff (z : Fin 6 → K) (c : Fin m → Fin 6) :
    val (accepts c) (z,a,B,b) = true ↔ Witness a B b (z ∘ c) :=
  (Tableau.models_of (a := a) (C := B) (b := b) (A := Six m) (p := .snd) (x := ((z,a,B,b) : Six m K)) rfl).witness
    (p := candidate c) (v := z ∘ c) rfl

theorem choose_ok (z : Fin 6 → K) (h : ∃ c, Witness a B b (z ∘ c)) :
    ∃ c : Fin m → Fin 6, Witness a B b (z ∘ c) ∧ val (choose m) (z,a,B,b) = z ∘ c := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨i,hi,he⟩ := seek_hits (A := Six m) (B := Point m) (I := Fin m → Fin 6) (p := accepts) (x := ((z,a,B,b) : Six m K))
    ⟨c,(accepts_iff (a := a) (B := B) (b := b) z c).mpr hc⟩ candidate (.tab fun _ => .lit false)
  exact ⟨i,(accepts_iff (a := a) (B := B) (b := b) z i).mp hi,he⟩

theorem choose_cost {z : Fin 6 → K} {g : Gauge K} {h : ℕ}
    (hz : Stage.Alphabet g h z) (ha : Small g h a) (hB : Small g h B) (hb : Small g h b)
    (hw : ∃ c, Witness a B b (z ∘ c)) :
    ∃ v : Fin m → K,
      Run.Meets ((choose m).run (height g) (z,a,B,b)) v (cap (choose m)) (cap (choose m)*(h+1)) ∧
      Stage.Bounded g h v ∧ Witness a B b v := by
  obtain ⟨c,hc,he⟩ := choose_ok z hw
  have hlow : Low g h (Six m) (z,a,B,b) := by
    exact ⟨hz.2,ha,hB,hb⟩
  have hm := cap_meets (choose m) hlow
  rw [he] at hm
  exact ⟨z ∘ c,hm,fun i => hz.2 _,hc⟩

end Rank2.Internal.Frag
