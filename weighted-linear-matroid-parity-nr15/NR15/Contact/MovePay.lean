import NR15.Contact.Finish

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}
  {e : Fin m ↪ Fin n} {D : Matrix (Fin m) (Fin m) F} {c : Mem F} {d : Mem ℕ}
open NR53.Skew.Hubs
open scoped Classical

abbrev At (F : Type) := (Issue F × ℕ) × ℕ

theorem fixed_left : Fixed F (fun x : At F => left x.1.1 x.1.2 x.2) := by
  have u := Fixed.var (X:=At F) (F:=F)
  have a := u.fst.fst.snd
  exact (a.snd.snd.snd.fst.get u.snd).isZero.by_test
    (Flip.fixed_cell a.snd.fst (a.fst.inc u.fst.snd) (a.snd.snd.snd.snd.get u.snd)) (.lit 0)

theorem fixed_right : Fixed F (fun x : At F => right x.1.1 x.1.2 x.2) := by
  have u := Fixed.var (X:=At F) (F:=F)
  have a := u.fst.fst.snd
  exact (a.snd.snd.snd.fst.get u.fst.snd).isZero.by_test
    (Flip.fixed_cell a.snd.fst (a.snd.snd.snd.snd.get u.fst.snd) (a.fst.inc u.snd)) (.lit 0)

theorem fixed_square : Fixed F (fun x : At F => square x.1.1 x.1.2 x.2) := by
  have u := Fixed.var (X:=At F) (F:=F)
  have a := u.fst.fst.snd
  exact Flip.fixed_cell a.snd.fst (a.fst.inc u.fst.snd) (a.fst.inc u.snd)

theorem Room.entry {b : Box F} {m r : ℕ} (q : Room b h g) (p : 0 < δ)
    (a : r ≤ h*h) (d : m ≤ total b) :
    let u := Panel.fee δ h g (total b)
    (r:ℝ) ≤ u ∧ (m:ℝ) ≤ u ∧ (r:ℝ)*m ≤ u := by
  have i : (r:ℝ) ≤ (h:ℝ)*h := by exact_mod_cast a
  have j : (m:ℝ) ≤ total b := by exact_mod_cast d
  exact ⟨i.trans ((le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr q.size)).trans
    (q.base p)),j.trans (q.length p),
    (mul_le_mul i j (by positivity) (by positivity)).trans (q.base p)⟩

theorem paid_move (b : I → Box F) (a : I → Move F) (H G : I → ℕ) (d : 0 < δ)
    (q : ∀ i, Room (b i) (H i) (G i)) (z : ∀ i,
      Aux.height (b i).2 ≤ H i * H i ∧ (a i).1.2 ≤ H i * H i ∧ (a i).1.1 ≤ total (b i)) :
    Paid F (fun i => (b i,a i)) (fun i => move (b i) (a i))
      (fun i => Panel.fee δ (H i) (G i) (total (b i))) := by
  let T := fun i => Panel.fee δ (H i) (G i) (total (b i))
  have t : Budget T := fun i => (q i).floor d
  have v : Paid F (fun i => (b i,a i)) (fun i => send (b i) (a i)) T :=
    Paid.input.fst.snd.fst.pair (Paid.input.fst.fst.fst.fst.pair
      ((Paid.input.fst.seq (paid b H G d q)).pair Paid.input.snd))
  have u := Fixed.var (X:=Issue F) (F:=F)
  have e : ∀ i, Aux.width (b i).2 ≤ total (b i) := fun _ => Nat.le_add_left _ _
  apply v.seq
  exact Paid.input.fst.pair
    ((u.fst.snd.payRect u.snd.snd.snd.fst.fst fixed_left _ t
      (fun i => (q i).entry d (z i).1 (z i).2.2)).pair
    ((u.snd.snd.snd.fst.snd.payRect u.fst.fst fixed_right _ t
      (fun i => (q i).entry d (z i).2.1 (e i))).pair
      (u.fst.snd.payRect u.fst.fst fixed_square _ t
      (fun i => (q i).entry d (z i).1 (e i)))))


end NR15.Contact
