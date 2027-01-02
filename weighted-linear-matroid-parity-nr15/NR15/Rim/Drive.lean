import NR15.Rim.Cleared

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rim

open NR15.Mouth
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
variable {r₀ : Bool}

open Matrix
variable {a₀ a₁ : Deck F n} {L : List (Stroke F n)}
  {G : Matrix (Fin n) (Fin n) F} {w : Glass F}


theorem pay_drive (q : 0 < δ) (v : ι → Job F) (N D : ι → ℕ)
    (h : ∀ i, Cleared δ (v i) (N i) (D i) (T i)) :
    Paid F v (fun i => drive (v i)) T := by
  have b : Budget T := fun i => le_trans
    (Nat.one_le_cast.mpr (Nat.le_add_left 1 _)) (h i).lead
  have x := Paid.input (F:=F) (a:=v) (T:=T)
  have y := (x.snd.fst.pair x.fst.snd.fst).seq (pay_lead _ b (fun i => (h i).lead))
  have k := x.snd.fst.snd.pair y
  have m : Paid F v (fun i => left (v i)) T := (show Fixed F left from by circuit).paid v b
  have d := m.seq ((pay_down _).mono (fun i => (h i).down))
  have u := ((x.fst.fst.pair x.fst.snd.fst).pair (k.pair d)).seq
    ((pay_up _).mono (fun i => (h i).up))
  exact (x.fst.pair (k.pair (x.snd.snd.snd.fst.pair u))).seq
    ((pay_painted q (fun i => canvas (v i)) N D (fun i => (h i).draw)).mono
      (fun i => (h i).time))

theorem Cleared.mono {v : Job F} {B B' : ℝ} (y : Cleared δ v N D B)
    (z : B ≤ B') : Cleared δ v N D B' :=
  ⟨y.lead.trans z,y.down.trans z,y.up.trans z,y.draw,y.time.trans z⟩


end NR15.Rim
