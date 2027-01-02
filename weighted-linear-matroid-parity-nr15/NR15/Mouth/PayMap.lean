import NR15.Mouth.Map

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
variable {s : Guide F}


abbrev Plot (F : Type) := Box × Guide F × Mem ℤ × Grid F
def draw (r : Plot F) := chart r.2.1 r.2.2.1 r.2.2.2 r.1

theorem pay_chart (v : ι → Plot F) :
    Paid F v (fun i => draw (v i)) (fun i => Shear.area (v i).1.1.1 (v i).1.2.1) := by
  let T := fun i => Shear.area (v i).1.1.1 (v i).1.2.1
  have b : Budget T := fun i => Shear.area_one _ _
  have w (i) : ((v i).1.2.1:ℝ) ≤ T i := (Shear.area_ok _ _).2.1
  have y := Paid.input (F:=F) (a:=v) (T:=T)
  have x := (Fixed.var (X:=Plot F) (F:=F)).fst
  have d : Fixed F (fun z : Plot F × ℕ =>
      point z.1.2.1 z.1.1.1.1 (slot z.1.1.2.1 z.2)) := by circuit
  have e : Fixed F (fun z : (Plot F × ℕ) × ℕ =>
      change z.1.1.2.1 z.1.2 (slot z.1.1.1.2.1 z.2)) := by circuit
  have g : Fixed F (fun z : Plot F × ℕ =>
      band z.1.2.1 z.1.2.2.1 (slot z.1.1.2.1 z.2)) := by
    let W := Plot F × ℕ
    have c : Fixed F (fun z : W => slot z.1.1.2.1 z.2) := by circuit
    have y := (Fixed.var (F:=F) (X:=W)).fst.snd
    have i : Fixed F (fun z : W => topID z.1.2.1.1 z.1.2.1.2.1 (slot z.1.1.2.1 z.2)) := by circuit
    have m : Fixed F (fun z : W => cached (z.1.2.1.1.2.1
      (topID z.1.2.1.1 z.1.2.1.2.1 (slot z.1.1.2.1 z.2))) (slot z.1.1.2.1 z.2)) := by circuit
    have r : Fixed F (fun z : W => cached (z.1.2.1.1.2.1
      z.1.2.1.2.1) (slot z.1.1.2.1 z.2)) := by circuit
    have o := m.snd.fst.asInt
    have a := ((y.snd.fst.get i).minus (m.fst.asInt.minus (o.plus o))).plus r.fst.asInt
    simp only [band,quote,two_mul]
    simpa only [decide_eq_true_eq] using (c.lt y.fst.snd.snd).branch (a.pair a) ((Fixed.int 1).pair (Fixed.int 0))
  have j := x.snd.fst.payTab (.num 0) d v b w
  have k := x.fst.fst.payRect x.snd.fst e v b (fun _ => Shear.area_ok _ _)
  have l := x.snd.fst.payTab ((Fixed.int 0).pair (Fixed.int 0)) g v b w
  exact y.fst.pair ((j.pair k).pair
    ((((Fixed.int 0).empty.paid v b).pair l).pair y.snd.snd.snd))

def painted (v : Plot F) := Shear.applied (draw v)

theorem pay_painted (q : 0 < δ) (v : ι → Plot F) (N D : ι → ℕ)
    (w : ∀ i, Shear.Fits (draw (v i)) (N i) 4 (D i)) :
    Paid F v (fun i => painted (v i))
      (fun i => let b := (v i).1
        Shear.shortPrice δ b.1.1 b.1.2 b.2.1 b.2.2 (N i) 4 (D i)) := by
  refine ((pay_chart v).mono ?_).seq
    (Shear.shortClaim q (fun i => draw (v i)) N (fun _ => 4) D w)
  intro i
  exact (Shear.shortRoom (w i).ready q.le).box


end NR15.Mouth
