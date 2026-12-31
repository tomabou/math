import Rank2.Prime.ParityChildren
import Rank2.Prime.ParityAtom
import Rank2.Internal.Product

/-! A transition acts only on two children. The only inversion routine used is
the proved elimination program returning a selected inverse. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Matrix Finset Code Run Internal

variable {I J T K : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype T] {H : Panel T K} {c : T → K}
    {s : I → Bool} {t : J → Bool} {g : Gauge K} {N b w u n C G h d : ℕ}

abbrev Square (T : Type) := Mat (Pair T) (Pair T)
abbrev Src (T : Type) := Both (Square T) (Table T Scalar)
abbrev Tags (T : Type) := Table T Flag
abbrev Decide (T : Type) := Code (Src T) (Tags T)
abbrev Tagged (T I : Type) := Both (Src T) (Tags I)

omit [Fintype I] [Fintype J] in
theorem invert_cost {A : Wire} [DecidableEq T] {p : Code A (Mat T T)}
    {q : Elim.Solve T T} {x : A K} {X : Matrix T T K} (hp : Cost g p x X w b)
    (hq : Elim.Gauss q u (4*n) G) (hi : Fintype.card T ≤ n) (hd : X.det ≠ 0) :
    Cost g ((p.seq q).seq .snd) x (X⁻¹ : Matrix T T K) (w+u) (solveH n G b) := by
  obtain ⟨r,P,hP,_,hc⟩ := solve_expr hp.expr hq hi
  have hu := isUnit_iff_ne_zero.mpr hd
  have he : X * P = 1 := by
    calc
      X * P = X * P * X * X⁻¹ := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
      _ = 1 := by rw [hP.exact,Matrix.mul_nonsing_inv _ hu]
  rw [← Matrix.inv_eq_right_inv he] at hc
  exact ⟨hc.1,hc.2⟩

omit [Fintype I] [Fintype J] [Fintype T] [DecidableEq K] [Field K] in
theorem area_bound {i j k : ℕ} (hn : 0 < n) (hi : i ≤ n) (hj : j ≤ n) :
    Code.matCost i j k ≤ (k+4)*(n*n) := by
  have h := Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_right (k+2) hj) 2)
  exact h.trans (by nlinarith only [Nat.le_mul_of_pos_left n hn])

def atomCode (T : Type) [Fintype T] : Decide T :=
  .tab fun i => .cond (.isZero (.get .fst (i,0) (i,1))) (.flag false) (.flag true)

omit [Fintype I] [Fintype J] in
theorem atom_ok [Subsingleton T] [DecidableEq T] (hh : Seen g N b H c) :
    ∃ a, Meets ((atomCode T).run (height g) (H,c)) a 18 0 ∧
      (packet H a c).det ≠ 0 := by
  let a := fun i => !decide (H (i,0) (i,1) = 0)
  have ht : ∀ i, a i = true ↔ H (i,0) (i,1) ≠ 0 := by simp [a]
  refine ⟨a,?_,atom hh.alt ht c⟩
  have hw (i : T) : Meets ((.cond (.isZero (.get .fst (i,0) (i,1))) (.flag false)
      (.flag true) : Code (Src T) Flag).run (height g) (H,c)) (a i) 7 0 := by
    by_cases h : H (i,0) (i,1) = 0 <;>
      simp [Meets,a,Code.run,Run.step,Run.pure,Run.bind,Code.get,atIdx,h]
  have hT := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton T)
  exact (Code.tab_meets hw).weaken (by omega) le_rfl

def take (f : I → T) : Code (Src T) (Src I) :=
  .pair (.matrix fun i j => .get .fst (grow f i) (grow f j))
    (.tab fun i => .atIdx .snd (f i))

omit [Fintype J] in
theorem take_ok (g : Gauge K) (H : Panel T K) (c : T → K)
    (hn : 0 < n) (hi : Fintype.card (Pair I) ≤ n) (f : I → T) :
    Meets ((take f).run (height g) (H,c)) (sub H f f,c ∘ f) (20*(n*n)) 0 := by
  have hH : Meets ((.fst : Code (Src T) (Square T)).run (height g) (H,c))
      H 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets ((.snd : Code (Src T) (Table T Scalar)).run (height g) (H,c))
      c 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he : Fintype.card I ≤ n := by
    rw [Fintype.card_prod,Fintype.card_fin] at hi
    omega
  have hm := matrix_meets (M := sub H f f) (f := fun i j => .get .fst (grow f i) (grow f j))
    (fun i j => get_meets (grow f i) (grow f j) hH)
  have ht := Code.tab_meets (fun i => atIdx_meets (f i) hc)
  exact (pair_meets hm ht).weaken (by
    have ha := Code.area hn hi hi (w:=0+4) (by decide)
    have hl := he.trans (Nat.le_mul_of_pos_left n hn)
    omega) le_rfl

end Rank2.Parity

