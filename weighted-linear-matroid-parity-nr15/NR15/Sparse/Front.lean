import NR15.Sparse.Meter
import NR15.Sparse.Head
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shuttle

open NR53 Matrix Finset Module NR53.Wedge NR53.Skew Spin Spin.Deferred
open NR53.Branched Spin.Deferred.Ledger Wedge.Recover
open Spin.Deferred.Circuit
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y : Type}
  {m n r k j o i h : ℕ} {T U : I → ℝ} {a : I → X}
  {V : Type} [Fintype V] [DecidableEq V] {g : V} {B : Base V n} {D : V → Act F n}
  {e : Fin m ↪ Fin n} {H : Form F (Fin m → F)} {σ : Fin m → Bool}
  {l : List V} {d : Desk F} {b : Flip.Board F} {x : Flank F}

variable {N R J : I → ℕ}

theorem paid_atop (a : I → Desk F) (w : ∀ i, Head (a i) (N i) (R i) (J i)) :
    Paid F a (fun i => atop (a i)) (fun i => rate (N i) (R i) (J i)) := by
  let T := fun i => rate (N i) (R i) (J i)
  have x := Paid.input (F:=F) (a:=a) (T:=T)
  have q : Budget T := fun _ => one ..
  have g : Paid F a (fun i => (a i).screen.outBoard) T :=
    ((Desk.fixed_screen Fixed.var).paid a q).seq
      ((Window.paid_board _).mono (fun i => (w i).out))
  have h : Paid F a (fun i => firstBoard (a i)) T :=
    (x.pair g).seq ((pay_insertion true _).grow 2
      (fun i => by simpa using (w i).stamp))
  exact ((x.pair h).pair h).seq ((pay_decorate false _).mono (fun i => (w i).print))

theorem paid_middle (a : I → Desk F) (w : ∀ i, Panel (a i) (N i) (R i) (J i)) :
    Paid F a (fun i => middleBoard (a i)) (fun i => rate (N i) (R i) (J i)) := by
  let T := fun i => rate (N i) (R i) (J i)
  let X := fun i => flank (a i) (atop (a i))
  have c := fun i => (w i).head
  have q : Budget T := fun _ => one ..
  have u : ∀ i, Fit (X i) (N i) (R i) (J i) :=
    fun i => ⟨w i,(c i).width,(c i).height⟩
  have f : ∀ i, ((atop (a i)).1:ℝ) ≤ T i :=
    fun i => (Nat.cast_le.mpr (c i).width.le).trans ((stageBudget.lower _ _).trans (funds ..))
  have z : Paid F a X T :=
    (Paid.input.pair (Shuttle.paid_atop a c)).seq (paid_flank _ q f)
  have p := z.seq (paid_first X u (fun i => (c i).valid))
  let y := fun i => (X i,first (X i))
  have s : Paid F a (fun i => (X i).ready.post) T :=
    ((z.pair p).seq (paid_second y u)).congr (fun i => (c i).sweep)
  have b := z.fst.snd
  exact b.fst.pair (b.snd.fst.pair ((z.snd.pair s).seq (Flip.paid_write _ q
    (fun i => (available (c i).height (N i) (J i)).1))))

theorem paid_front' (a : I → Desk F) (w : ∀ i, Panel (a i) (N i) (R i) (J i)) :
    Paid F a (fun i => frontBoard (a i)) (fun i => ((N i+1:ℕ):ℝ)*R i*((J i:ℝ)+1)) := by
  have z := (Paid.input.pair (Shuttle.paid_middle a w)).seq ((pay_insertion false _).grow 2
    (fun i => by simpa using (w i).head.last))
  exact z.grow 6 (fun i => by simpa using scale (N i) (J i) (w i).positive)


end NR15.Shuttle
