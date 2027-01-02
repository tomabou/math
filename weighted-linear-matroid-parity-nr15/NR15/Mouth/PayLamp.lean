import NR15.Mouth.Leader
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mouth

open NR53 NR53.Front NR15.Ridge NR15.Crown Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k m d t l r b u v o i₀ j₀ : ℕ}
  {a : Deck F n} {i j h : Fin n} {χ : Fin n → Bool} {π : Fin n → ℤ}
  {g c : Fin n → ℕ} {N R : ℕ} {ι : Type*} {T : ι → ℝ}
variable {p : Scale} {S U V : Set (Fin n)}
variable {x : Shear.Chart F} {δ : ℝ} {H D : ℕ}
variable {A B : Grid F} {X Y : ℕ → Fin n → F}
variable {z : Glass F} {f : Mem ℤ} {α : Mem ℕ}


abbrev Beam (F : Type) := Scale × Glass F

theorem pay_lamp (v : ι → Beam F × ℕ) (b : Budget T)
    (m : ∀ i, ((v i).1.2.1.1:ℝ) ≤ T i) :
    Paid F v (fun i => lamp (v i).1.1 (v i).1.2 (v i).2) T := by
  have count := (Fixed.var (F:=F) (X:=Beam F × ℕ)).fst.snd.fst.fst
  have put : Fixed F (fun w : ((Beam F × ℕ) × ℕ) × Mem ℕ =>
      let q := name w.1.1.1.2 w.1.1.2 w.1.2
      store w.2 q (w.2 q + value w.1.1.1.1 w.1.2)) := by circuit
  have h := count.payScan (Fixed.num 0).empty put v b m
  have heat : Fixed F (fun w : ((Beam F × ℕ) × Mem ℕ) × ℕ =>
      hot w.1.1.1.1 w.1.1.1.2 w.1.1.2 w.1.2 w.2) := by circuit
  have a := Paid.input (F:=F) (a:=v) (T:=T)
  have k := a.pair h
  have l := k.seq ((Fixed.left.seq count).argmax heat (Fixed.int 0) _ b m)
  exact ((k.pair l).thenFixed heat b).pair l

theorem pay_winner (v : ι → ℕ × Rail) (b : Budget T)
    (m : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => winner (v i).1 (v i).2) T := by
  have u := Fixed.var (X:=(ℕ × Rail) × ℕ) (F:=F)
  have k := Fixed.left.argmax (u.fst.snd.get u.snd).fst u.snd.asInt v b m
  exact (Paid.input.pair k).thenFixed ((show Fixed F
    (fun w : (ℕ × Rail) × ℕ => if (w.1.2 w.2).1 then ((w.1.2 w.2).2,w.2+1) else (0,0))
    from by circuit)) b


end NR15.Mouth
