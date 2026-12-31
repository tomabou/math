import NR53.RelayBooked
import NR53.RelayBoundary

/-! A velocity update that changes activity is issued directly in the final direction for this instant. Count starts by the decrease in the number of missing final registrations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm.Relay
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j h r s t w c l : ℕ}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {Q V : Axis}
  {a : Front.Drive F} {v : Held.Frame F} {g : Routing}
variable {x : Book} {d d' : Data} {q : Order} {p : Scan F} {r₀ : Jump} {y : State} {B : ℝ}
variable {b₀ : Initial} {ops : Mem Order} {board : Mem (Held.Frame F)} {ref : Mem (Front.Drive F)}
variable {b : Bool} {s₀ : Status}

def Toward (q : Order) (b : Bool) (Y : Finset ℕ) :=
  tag q = 1 → dir q = b → (rate q = -1 ↔ axis q ∈ Y)

theorem Allowed.missing {Y : Finset ℕ} (z : Allowed u s₀ q v w a) (e : Toward q b Y) :
    beginOne q b + #(Y \ falling u b (after s₀ q a)) = #(Y \ falling u b s₀) := by
  by_cases f : tag q = 1
  · by_cases t : dir q = b
    · subst b
      rw [z.switch f]
      simp only [Allowed,Legal,f,show (1:ℕ) ≠ 0 by decide,↓reduceIte] at z
      have g : rate q = -1 ↔ s₀.2.1 (dir q) (axis q) ≠ -1 := z.2.2
      by_cases r : rate q = -1
      · have x := (e f rfl).mp r
        have h : axis q ∈ Y \ falling u (dir q) s₀ :=
          mem_sdiff.mpr ⟨x,fun v => g.mp r (falls_iff.mp v).2⟩
        have l : Y \ insert (axis q) (falling u (dir q) s₀) =
            (Y \ falling u (dir q) s₀).erase (axis q) := by
          ext; simp only [mem_sdiff,mem_insert,mem_erase];tauto
        simp only [l,beginOne,f,r,↓reduceIte,and_self]
        rw [add_comm,card_erase_add_one h]
      · have x := mt (e f rfl).mpr r
        have l : Y \ (falling u (dir q) s₀).erase (axis q) =
            Y \ falling u (dir q) s₀ := by
          ext i
          by_cases a : i = axis q <;> simp [a,x]
        simp [beginOne,r,l]
    · rw [z.change f t];simp [beginOne,t]
  rw [z.shift f];simp [beginOne,f]

def expected (u : Plan) (b : Bool) (a : Front.Drive F) :=
  (Finset.range (sources u b)).filter (fun j => frontSpeed a b j = -1)

theorem Allowed.fixed (z : Allowed u s₀ q v w a) (e : tag q = 2) (b : Bool) :
    falling u b s₀ = expected u b a := by
  simp only [Allowed,Legal,e,show (2:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 1 by decide,↓reduceIte] at z
  apply filter_congr
  intro i h
  have g : s₀.2.1 b i = frontSpeed a b i := z.rates _ _ (mem_range.mp h)
  rw [g]

end NR53.Alarm.Relay
