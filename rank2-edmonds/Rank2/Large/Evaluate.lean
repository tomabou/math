import Rank2.Large.Order
import Rank2.Large.Dual

/-! Evaluate the pencil, compute its Gaussian pivot, and expose the three transfer matrices. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.Large.Batch
open Matrix Finset Module Run Code Scheme Polynomial Transfer Pencil

variable {d m n p r G b h : ℕ} {I J K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [DecidableEq I] [DecidableEq J]
  {R Z : ℕ[X]} {g : Gauge K} {z : Fin d → K} {t : Fin m → K}
  {D : Instance m I J K} {S W : Finset (Fin m)}
  {L : Matrix I (Line m) K} {u : Resources d m r G R Z} {a : Named m r}
  {v₀ : Data n p m K} {s : Support m} {P : Matrix (Fin p) (Fin n) K}
  {J' : Type} [Fintype J'] [Online.Address J'] [DecidableEq J'] {T : Instance m I J' K}
  {E : Matrix a.F I K} {x y t' : Fin m → K}
  {N w H : ℕ} {k : Scheme N w H G}
  {V : Wire} {ξ : V K}


namespace Evaluate
abbrev Input (n p m : ℕ) := Both (Big n p m) (Point m)

def diagCell (n p : ℕ) (i j : Line m) :
    Code (Both (Input n p m) (Mask m)) Scalar :=
  if i = j then .cond (.atIdx .snd i.1) (.atIdx (.seq .fst .snd) i.1) (.lit false)
  else .lit false

def diagonal (n p : ℕ) (S : Finset (Fin m)) :
    Code (Input n p m) (Mat (Line m) (Line m)) :=
  .keep (PutMask.buildSet S) (matrix (diagCell n p))

def code (k : Scheme N w H G) (n p : ℕ) (S : Finset (Fin m)) :
    Code (Input n p m) (Original m (Fin n) (Fin p)) :=
  let B : Code (Input n p m) (Rect n p) := .seq .fst .fst
  let U : Code (Input n p m) (Mat (Fin n) (Line m)) := .seq .fst (.seq .snd .fst)
  let V : Code (Input n p m) (Mat (Line m) (Fin p)) := .seq .fst (.seq .snd .snd)
  let A := Scheme.plus B (k.times (k.times U (diagonal n p S)) V)
  let P := k.pinv A
  let O := Scheme.minus (ident (Line m)) (ident (Line m))
  .pair (Scheme.minus U (k.times A (k.times P U)))
    (.pair (Scheme.minus O (k.times (k.times V P) U))
      (Scheme.minus V (k.times (k.times V P) A)))

theorem diagonal_ok (k : Scheme N w H G) (h : Stage.Bounded g b t) (hb : 2 ≤ b)
    (s : Support m) (hm : Fintype.card (Line m) ≤ N) (B : Big n p m K) :
    k.Done g b (B,t) (diagonal n p (active s)) (scales (masked s t)) 1 := by
  let z : Both (Input n p m) (Mask m) K := ((B,t),PutMask.bits (active s))
  have hx : Meets ((Code.snd : Code (Both (Input n p m) (Mask m)) _).run (height g) z)
      (PutMask.bits (active s)) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets ((Code.seq .fst .snd : Code (Both (Input n p m) (Mask m)) _).run
      (height g) z) t 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh (i j : Line m) :
      Forest.Gives g (diagCell n p i j) z (scales (masked s t) i j) 5 b := by
    by_cases he : i = j
    · subst j
      have hp := PutMask.read_ok hx i.1
      rw [diagCell,ite_eq_left rfl,scales,Matrix.diagonal_apply_eq,masked]
      by_cases hy : i.1 ∈ active s
      · rw [ite_eq_left ((active_iff ..).mp hy)]
        exact ⟨(Code.cond_meets (hp.yes hy) (atIdx_meets _ ht)).weaken le_rfl
          (Nat.zero_le _),h _⟩
      · rw [ite_eq_right (fun hu => hy ((active_iff ..).mpr hu))]
        have hz := Forest.Gives.zero g z
        exact ⟨(Code.cond_meets (hp.no hy) hz.meets).weaken (by decide) (by omega),
          hz.2.trans hb⟩
    · rw [diagCell,ite_eq_right he,scales,Matrix.diagonal_apply_ne _ he]
      exact (Forest.Gives.zero _ _).weaken (by decide) hb
  have h' : b ≤ roof N H G b 1 := roof_mono N H G b (Nat.zero_le 1)
  have hs := PutMask.buildSet_ok (active s) (height g) (W := Input n p m) (B,t)
  have hr := matrix_meets (g := g) (f := diagCell n p) (M := scales (masked s t))
    (x := z) (fun i j => (hh i j).meets)
  refine ⟨(Code.keep_meets hs hr).weaken ?_ (by omega),fun i j => (hh i j).2.trans h'⟩
  rw [one_mul]
  refine le_trans ?_ k.area
  rw [Fintype.card_fin]
  have hu := matCost_mono hm hm (le_refl 5)
  have ha : N ≤ N*N := by simpa only [sq] using Nat.le_self_pow (by decide : 2 ≠ 0) N
  rw [line_size] at hm
  refine (Nat.add_le_add_left hu _).trans ?_
  unfold matCost
  rw [Nat.mul_add,← Nat.mul_assoc]
  omega

theorem code_ok (k : Scheme N w H G) (ha : InputBound g b v₀) (ht : Stage.Bounded g b t)
    (hb : 2 ≤ b) (s : Support m)
    (hi : Fintype.card (Fin n) ≤ N) (hj : Fintype.card (Fin p) ≤ N)
    (hm : Fintype.card (Line m) ≤ N) :
    ∃ e P, Elim.Pivot (atPoint v₀ s t) e P ∧
      (baseInstance v₀ s t P).Small g (roof N H G b 12) ∧
      Meets ((code k n p (active s)).run (height g) ((base v₀,Pencil.u v₀,v v₀),t))
        (baseInstance v₀ s t P).data (36*w) (roof N H G b 12) := by
  let B : Big n p m K := (base v₀,Pencil.u v₀,v v₀)
  let ξ : Input n p m K := (B,t)
  have hB : k.Done g b ξ (.seq .fst .fst) (base v₀) 0 :=
    Done.start k ⟨rfl,le_rfl,le_rfl⟩ ha.1
  have hU : k.Done g b ξ (.seq .fst (.seq .snd .fst)) (Pencil.u v₀) 0 :=
    Done.start k ⟨rfl,le_rfl,le_rfl⟩ ha.2.1
  have hV : k.Done g b ξ (.seq .fst (.seq .snd .snd)) (v v₀) 0 :=
    Done.start k ⟨rfl,le_rfl,le_rfl⟩ ha.2.2
  have hX := diagonal_ok k ht hb s hm B
  have hA := hB.add ((hU.mul hX hi hm hm).mul hV hi hm hj) hi hj
  rw [← atPoint_formula] at hA
  obtain ⟨e,P,hP,hp⟩ := hA.pivot hi hj
  have hI := ident_ok k g b ξ hm
  have hL := hU.sub (hA.mul (hP.mul hU hj hi hm) hi hj hm) hi hm
  have hR := hV.sub ((hV.mul hP hm hj hi).mul hA hm hi hj) hm hj
  have hC := (hI.sub hI hm hm).sub ((hV.mul hP hm hj hi).mul hU hm hi hm) hm hm
  rw [sub_self,zero_sub] at hC
  have hl := (hL.atMost (by decide : 12 ≤ 12)).expr
  have hc := (hC.atMost (by decide : 11 ≤ 12)).expr
  have hr := (hR.atMost (by decide : 12 ≤ 12)).expr
  refine ⟨e,P,hp,⟨hl.2,hc.2,hr.2⟩,?_⟩
  exact (pair_meets hl.1 (pair_meets hc.1 hr.1)).weaken (by omega) (by omega)

end Evaluate
end Rank2.Large.Batch
