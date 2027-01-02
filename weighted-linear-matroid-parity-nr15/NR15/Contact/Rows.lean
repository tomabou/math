import NR15.Contact.Column

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

/-- Compact a flagged set of rows, materialize only those rows,
then scatter them back to their original indices. -/
def selected (n : ℕ) (d : Mem Bool) (G : Grid F) : Grid F :=
  let l := NR53.enumerate d n
  Flip.writeRows l.2 (rectangle l.1 n (fun i j => G (l.2 i) j)) l.1

theorem selected_at {d : Mem Bool} {i j : ℕ}
    (hi : i < n) (hj : j < n) (G : Grid F) (w : d i = true) :
    selected n d G i j = G i j := by
  obtain ⟨k,h,rfl⟩ := (enumerate_spec d n).all i hi w
  rw [selected]
  rw [Flip.writes _ (enumerate_spec d n).inject k h,rectangle_in _ h hj]

theorem pay_selected {T : I → ℝ} {U : Type} {a : I → U}
    {n : U → ℕ} {b : U → Mem Bool} {g : (U × ℕ) × ℕ → F}
    (v : Fixed F n) (z : Fixed F b) (e : Fixed F g)
    (h : Budget T)
    (l : ∀ i, let k := (NR53.enumerate (b (a i)) (n (a i))).1
      (k:ℝ) ≤ T i ∧ (n (a i):ℝ) ≤ T i ∧ (k:ℝ) * n (a i) ≤ T i) :
    Paid F a (fun i => selected (n (a i)) (b (a i)) (fun r j => g ((a i,r),j))) T := by
  have x := Fixed.var (F:=F) (X:=U × ℕ)
  have y := Fixed.var (F:=F) (X:=U × Ids)
  have w := Fixed.var (F:=F) (X:=((U × Ids) × ℕ) × ℕ)
  let s := fun i => (a i,NR53.enumerate (b (a i)) (n (a i)))
  have f : Paid F a s T := Paid.input.pair (v.enumerate ((x.fst.seq z).get x.snd)
    a h (fun i => (l i).2.1))
  have p := y.snd.fst.payRect (y.fst.seq v)
    (((w.fst.fst.fst.pair (w.fst.fst.snd.snd.get w.fst.snd)).pair w.snd).seq e) s h l
  exact (f.snd.pair (f.seq p)).seq (Flip.paid_write _ h (fun i => (l i).1))


end NR15.Contact
