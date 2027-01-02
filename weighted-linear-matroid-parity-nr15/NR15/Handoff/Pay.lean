import NR15.Handoff.Call

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}


variable {a₀ : Batch F} {s : Bool} {v₀ : ι → Batch F}

namespace Ready

theorem size (y : Ready δ a₀ v) (s : Bool) :
    ((frame s a₀).2:ℝ) ≤ v ∧ ((frame s a₀).1.1:ℝ) ≤ v ∧
      ((frame s a₀).2:ℝ)*(frame s a₀).1.1 ≤ v := by
  refine ⟨?_,?_,y.area _⟩
  · cases s
    · exact y.wide
    · exact y.rows
  · cases s
    · exact (Nat.cast_le.mpr (amount _ _)).trans y.rows
    · exact (Nat.cast_le.mpr (amount _ _)).trans y.wide

variable (h₀ : ∀ i, Ready δ (v₀ i) (T i))
include h₀

theorem pay_frame (s : Bool) : Paid F v₀ (fun i => frame s (v₀ i)) T := by
  have b : Budget T := fun i => (h₀ i).pos
  have x := Paid.input (F:=F) (a:=v₀) (T:=T)
  have n := x.fst.fst.snd.fst.fst
  have u := x.fst.snd.fst
  cases s
  · exact ((x.fst.snd.snd.pair u).seq (pay_ids _ b (fun i => (h₀ i).rows))).pair n
  · exact ((x.fst.snd.snd.pair n).seq (pay_ids _ b (fun i => (h₀ i).wide))).pair u

theorem pay_query (d₀ : 0 < δ) (s : Bool) :
    Paid F v₀ (fun i => applyTo (query s (v₀ i))) T := by
  have b : Budget T := fun i => (h₀ i).pos
  have x := Paid.input (F:=F) (a:=v₀) (T:=T)
  have k := pay_frame h₀ s
  have l := (k.pair x.snd.fst).seq (pay_pull s _ b fun i => (h₀ i).size s)
  exact ((x.fst.fst.pair (k.snd.pair k.fst.fst)).pair l).seq
    (pay_use d₀ _ b fun i => (h₀ i).pass s)

theorem pay_cross (d₀ : 0 < δ) : Paid F v₀ (fun i => cross (v₀ i)) T := by
  have b : Budget T := fun i => (h₀ i).pos
  have x := Paid.input (F:=F) (a:=v₀) (T:=T)
  have a := ((pay_frame h₀ false).pair (x.snd.snd.pair (pay_query h₀ d₀ false))).seq
    (pay_write false _ b fun i => (h₀ i).area false)
  exact ((pay_frame h₀ true).pair (a.pair (pay_query h₀ d₀ true))).seq
    (pay_write true _ b fun i => (h₀ i).area true)

end Ready


end NR15.Handoff
