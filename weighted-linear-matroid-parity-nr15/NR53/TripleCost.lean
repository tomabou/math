import NR53.TripleWrite
import NR53.HIPinCost

/-! Each of the three edits is charged for its own two class reads
and its own independently evaluated field arithmetic. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}
variable {q : I → X} {a : I → MapKey} {p : I → Pin}
  {G : I → Grid F} {i j : I → ℕ}
variable {H : I → Grid F} {b : I → ℕ}

theorem fixed_ink : Fixed F (fun x : Grid F × (ℕ × ℕ) × F => ink x.1 x.2.1.1 x.2.1.2 x.2.2) := by
  have w := Fixed.var (F := F) (X := Grid F × (ℕ × ℕ) × F)
  have r := w.snd.fst.fst
  exact w.fst.put r ((w.fst.get r).put w.snd.fst.snd w.snd.snd)

theorem paid_imprint (ha : Paid F q a T) (hp : Paid F q p T) (hg : Paid F q G T)
    (hh : Paid F q H T) (hi : Paid F q i T) (hj : Paid F q j T)
    (h : Budget T) (lim : ∀ z, ((a z).1:ℝ) ≤ T z) :
    Paid F q (fun z => imprint (p z) (replacement (a z) (p z) (G z)) (H z) (i z) (j z)) T := by
  have w := Fixed.var (F := F) (X := Pin × ℕ × ℕ)
  have pair := (hp.pair (hi.pair hj)).thenFixed
    (w.fst.snd.snd.branch w.snd (w.snd.snd.pair w.snd.fst)) h
  have v := paid_replacement ha hp hg pair.fst pair.snd h lim
  exact (hh.pair (pair.pair v)).thenFixed fixed_ink h

theorem paid_triple (ha : Paid F q a T) (hp : Paid F q p T) (hg : Paid F q G T)
    (hh : Paid F q H T) (hi : Paid F q i T) (hb : Paid F q b T)
    (h : Budget T) (lim : ∀ z, ((a z).1:ℝ) ≤ T z) :
    Paid F q (fun z => triple (p z) (b z) (replacement (a z) (p z) (G z)) (H z) (i z)) T := by
  have l := paid_imprint ha hp hg hh hi hp.snd.fst.fst h lim
  have r := paid_imprint ha hp hg l hi hp.fst.snd h lim
  exact paid_imprint ha hp hg r hi hb h lim

theorem paid_print (a : I → MapKey) (p : I → Pin) (b : I → ℕ) (G : I → Grid F) (l : I → Ids)
    (h : Budget T) (u : Budget U) (lim : ∀ z, ((a z).1:ℝ) ≤ U z)
    (vol : ∀ z, (((l z).1:ℝ)+1)*U z ≤ T z) :
    Paid F (fun z => (a z,p z,b z,G z,l z))
      (fun z => printAll (p z) (b z) (replacement (a z) (p z) (G z)) (G z) (l z)) T := by
  let raw := fun z => (a z,p z,b z,G z,l z)
  have src := Paid.input (F := F) (a := raw) (T := T)
  have v := (src.snd.snd.snd.snd.pair src.snd.fst.snd.fst.snd).thenFixed
    (Tape.fixed_push Fixed.left Fixed.right) h
  apply Tape.paid_fold (f := fun z => triple (p z) (b z) (replacement (a z) (p z) (G z)))
    h u v src.snd.snd.snd.fst (by intro z; simp only [Tape.push,Nat.cast_add,Nat.cast_one]; exact vol z)
  have s := Paid.input (F := F) (a := fun j : I × Grid F × ℕ => (raw j.1,j.2))
    (T := fun j => U j.1)
  exact paid_triple s.fst.fst s.fst.snd.fst s.fst.snd.snd.snd.fst s.snd.fst s.snd.snd
    s.fst.snd.snd.fst (fun j => u j.1) (fun j => lim j.1)

end NR53.Ordinary.HI
