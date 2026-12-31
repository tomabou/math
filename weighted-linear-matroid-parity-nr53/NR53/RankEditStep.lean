import NR53.RankFileRead
import NR53.RankFileInit
import NR53.Amortized

/-! Scalar programs prepare the insertion cut and both name tables. A deletion uses only an indicator update. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {T₀ : I → ℝ} {x₀ : I → X} {t₀ : X → Book} {q₀ : X → Anchor}
  {e₀ : X → Edit} {h₀ : X → ℕ}

def input (H : ℕ) (t : Book) (e : Edit) : Request :=
  ((H,t.1.1),point t e.2.2,t.1.2,rowBit e.2.1)

theorem fixed_point (b : Fixed F t₀) (a : Fixed F q₀) :
    Fixed F (fun x => point (t₀ x) (q₀ x)) := by
  have q := b.fst.fst.fst.snd.fst
  exact a.fst.branch (q.get (b.snd.fst.get a.snd)) (q.get (.num 0))

theorem fixed_input (h : Fixed F h₀) (b : Fixed F t₀) (e : Fixed F e₀) :
    Fixed F (fun x => input (h₀ x) (t₀ x) (e₀ x)) := by
  have r := e.snd.fst
  have w : Fixed F (fun x => !(e₀ x).2.1) :=
    (r.branch (.bit false) (.bit true)).congr (by intro x;cases (e₀ x).2.1 <;> rfl)
  exact (h.pair b.fst.fst).pair
    ((fixed_point b e.snd.snd).pair (b.fst.snd.pair (r.pair (w.pair (.bit false)))))

theorem paid_add (h : Fixed F h₀) (b : Fixed F t₀) (e : Fixed F e₀) (x : I → X) :
    Paid F x (fun i => add (h₀ (x i)) (t₀ (x i)) (e₀ (x i)).1.2 (e₀ (x i)).2.1 (e₀ (x i)).2.2)
      (fun i => (requestCost (input (h₀ (x i)) (t₀ (x i)) (e₀ (x i))):ℝ)) := by
  let req := fun i => input (h₀ (x i)) (t₀ (x i)) (e₀ (x i))
  have g : Budget (fun i => (requestCost (req i):ℝ)) :=
    volume_budget (fun i => (req i).1.1) (fun i => chosen (req i))
  have m := ((fixed_input h b e).paid x g).seq ((insert_program F).pull req)
  have a := b.fst.snd
  have j := e.fst.snd
  exact (m.pair ((a.inc (.num 1)).paid x g)).pair
    (((b.snd.fst.put j a).pair (b.snd.snd.put a j)).paid x g)

theorem paid_remove (h : Fixed F h₀) (b : Fixed F t₀) (e : Fixed F e₀) (x : I → X) :
    Paid F x (fun i => remove (h₀ (x i)) (t₀ (x i)) (e₀ (x i)).1.2)
      (fun i => (access (h₀ (x i)):ℝ)) := by
  have z := Fixed.bit false (F:=F) (X:=X)
  have m := paid_adjust h b.fst.fst (b.snd.fst.get e.fst.snd) (z.pair (z.pair z)) x
  have g := b.paid x (access_budget (fun i => h₀ (x i)))
  exact (m.pair g.fst.snd).pair g.snd

/-! Uniform deterministic edit execution. Only the branch actually taken contributes its update bound. -/
theorem fee_pos (H : ℕ) (t : Book) (e : Edit) : 1 ≤ fee H t e := by
  unfold fee effort volume access
  split <;> omega

theorem paid_step (h : Fixed F h₀) (b : Fixed F t₀) (e : Fixed F e₀) (x : I → X) :
    Paid F x (fun i => step (h₀ (x i)) (t₀ (x i)) (e₀ (x i)))
      (fun i => (fee (h₀ (x i)) (t₀ (x i)) (e₀ (x i)):ℝ)) := by
  let p := fun i => (e₀ (x i)).1.1
  have g : Budget (fun i => (fee (h₀ (x i)) (t₀ (x i)) (e₀ (x i)):ℝ)) := by
    intro i
    simpa using (Nat.cast_le (α:=ℝ)).mpr (fee_pos (h₀ (x i)) (t₀ (x i)) (e₀ (x i)))
  unfold step
  apply Paid.choose g (e.fst.fst.paid x g)
  · exact (paid_add h b e (fun i : {i // p i = true} => x i.val)).mono fun i =>
      by rw [fee,ite_eq_left i.property];exact le_rfl
  exact (paid_remove h b e (fun i : {i // p i = false} => x i.val)).mono fun i =>
    by rw [fee,ite_eq_right (Bool.eq_false_iff.mp i.property)]

end NR53.OrderTree.Log
