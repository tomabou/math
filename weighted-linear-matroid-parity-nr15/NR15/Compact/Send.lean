import NR15.Compact.Price

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Compact

open NR53 NR15.Shear Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n i j k l t u N D H b c : ℕ} {δ : ℝ}
  {g : Mem Bool} {x : Chart F} {A : Grid F} {q : Grid ℤ}
variable {d : Directory}

variable {p : Mouth.Scale} {a a₀ a₁ : Ridge.Deck F n} {π : Fin n → ℤ} {χ : Fin n → Bool}
  {h : Fin n} {m : Fin n → ℕ} {w z : Mouth.Glass F} {f : Mem ℤ}
  {L : List (Ridge.Stroke F n)} {G : Matrix (Fin n) (Fin n) F} {X : ℕ → Fin n → F}


theorem pay_index (v : ι → Mouth.Glass F × ℕ) (b₀ : Budget T)
    (e : ∀ i, ((v i).2:ℝ) ≤ T i) :
    Paid F v (fun i => index (v i).1 (v i).2) T := by
  have g : Fixed F (fun t : (Mouth.Glass F × ℕ) × ℕ =>
      decide (t.2 = 0) || decide (0 < t.1.1.2.2 t.2)) := by circuit
  have a := Fixed.right.payTab (Fixed.bit false) g v b₀ e
  exact (a.pair Paid.input.snd).seq (pay_build _ b₀ e)

theorem pay_send (q : 0 < δ) (v : ι → Rim.Job F) (N D : ι → ℕ)
    (h : ∀ i, Ready δ (v i) (N i) (D i) (T i)) :
    Paid F v (fun i => send (v i)) T := by
  have b₀ : Budget T := fun i => (area_one _ _).trans (h i).box
  have x := Paid.input (F:=F) (a:=v) (T:=T)
  have y := (x.snd.fst.pair x.fst.snd.fst).seq (Mouth.pay_lead _ b₀ (fun i => (h i).lead))
  have k := x.snd.fst.snd.pair y
  have m : Paid F v (fun i => Rim.left (v i)) T :=
    (show Fixed F Rim.left from by circuit).paid v b₀
  have d := m.seq ((Rim.pay_down _).mono (fun i => (h i).down))
  have u := ((x.fst.fst.pair x.fst.snd.fst).pair (k.pair d)).seq
    ((Rim.pay_up _).mono (fun i => (h i).up))
  have a := (x.fst.pair (k.pair (x.snd.snd.snd.fst.pair u))).seq
    ((Mouth.pay_chart _).mono (fun i => (h i).box))
  have g := (x.snd.fst.snd.pair x.fst.fst.fst).seq
    (pay_index _ b₀ (fun i => (area_ok _ _).1.trans (h i).box))
  exact (g.pair a).seq (pay_output _ q N D (fun i => (h i).closed) (fun i => (h i).draw)
    (fun i => (h i).box) (fun i => (h i).time))


end NR15.Compact
