import NR53.FirstTie
import NR53.AxialCode
import NR53.FixedLogic

/-! A call to the ordinary solver on this actual array returns
a maximum tie at the beginning of a digit. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Legs
open Wedge
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {e : ℕ}

def restrictCell (y : Result F) (i j : ℕ) : F :=
  if y.2.1 i + y.2.2 j = 0 then y.1 i j else 0

def firstInput (x : Data F) : Input F :=
  (x.1.1,rectangle x.1.rows (2*x.1.pairs) (restrictCell (beginTable x)),x.1.2.2)

theorem first_exact (x : Data F) (D : Prices x.1.rows e) (pos : 0 < x.1.rows)
    (eq : ∀ i, D.price i = x.2 i.val) (w : Weak x.1.matrix x.1.weight D)
    (J : Selection x.1.pairs) (S : Selection x.1.rows) :
    Completed (firstInput x).matrix J S ↔ Tight x.1.matrix x.1.weight D ∅ Finset.univ J S := by
  let y := beginTable x
  obtain ⟨b,h⟩ := correct x D pos eq w
  have r (i : Fin x.1.rows) : y.2.1 i = -(2*D.price i) := by rw [eq]; exact h i
  rw [← b.exact r]
  have m : (firstInput x).matrix = restrictPrice (asMat x.1.rows x.1.pairs y.1)
      (fun i => y.2.1 i.val) (fun j => y.2.2 (2*j.1.val+leg j.2)) := by
    ext i j
    have z : 2*j.1.val+leg j.2 < 2*x.1.pairs := by
      have a : j.1.val < x.1.pairs := j.1.isLt
      unfold leg; split <;> omega
    exact rectangle_in _ i.isLt z
  exact iff_of_eq (congrArg (fun A : Mat F x.1.rows x.1.pairs => Completed A J S) m)

theorem first_max (x : Data F) (D : Prices x.1.rows e) (pos : 0 < x.1.rows)
    (eq : ∀ i, D.price i = x.2 i.val) (w : Weak x.1.matrix x.1.weight D)
    {J : Selection x.1.pairs} {S : Selection x.1.rows}
    (h : Completed (firstInput x).matrix J S)
    (u : ∀ K, Free (firstInput x).matrix K → K.card ≤ J.card) :
    MaxTie x.1.matrix x.1.weight D ∅ Finset.univ J S := by
  refine ⟨(first_exact x D pos eq w _ _).mp h,fun K T t => ?_⟩
  have v : K.card ≤ J.card := u K ((first_exact x D pos eq w K T).mpr t).free
  have l : 2*J.card + S.card = x.1.rows := h.2
  have := t.basis.2
  omega

theorem paid_first (a : I → Data F) :
    Paid F a (fun i => firstInput (a i)) (fun i => time (a i)) := by
  let T := fun i => time (a i)
  have ht : Budget T := fun i => one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  let X := Data F × Result F
  have u := Fixed.var (F := F) (X := X)
  have y := Fixed.var (F := F) (X := (X × ℕ) × ℕ)
  have v := y.fst.fst.snd
  have g := ((v.snd.fst.get y.fst.snd).plus (v.snd.snd.get y.snd)).sameInt (.int 0)
  have cell := Fixed.by_test g ((v.fst.get y.fst.snd).get y.snd) (.lit 0)
  let b := fun i => (a i,beginTable (a i))
  have dims := u.fst.fst.fst
  have m := dims.fst.payRect ((Fixed.num 2).times dims.snd) cell b ht (by
    intro i
    dsimp only [b,Input.rows,Input.pairs,T,time]
    apply box_le (b := (a i).1.rows+1) (t := 2*(a i).1.pairs+1)
      (by omega) (by omega) (Nat.le_succ _) (Nat.le_succ _)
    push_cast; exact le_rfl)
  exact (Paid.input.pair (paid_entry a)).seq
    ((dims.paid b ht).pair (m.pair (u.fst.fst.snd.snd.paid b ht)))

end NR53.Legs
