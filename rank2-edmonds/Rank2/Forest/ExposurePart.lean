import Rank2.Forest.ExposureBranches

/-! Named addresses in one bounded query can repeat. All
conclusions below use only the positions explicitly listed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


variable {σ : Fin 6 → Fin m}

theorem fork_iff {i j k : Fin 6} :
    Fork (part W σ) i j k ↔ Fork W (σ i) (σ j) (σ k) :=
  ⟨fun h => ⟨h.left,h.right,h.large,h.small⟩,
    fun h => ⟨h.left,h.right,h.large,h.small⟩⟩

theorem corner_iff {i j k l p q : Fin 6} :
    Corner (part W σ) i j k l p q ↔ Corner W (σ i) (σ j) (σ k) (σ l) (σ p) (σ q) :=
  ⟨fun h => ⟨h.ku,h.tl,h.bad,h.kt,h.ul,h.kl⟩,fun h => ⟨h.ku,h.tl,h.bad,h.kt,h.ul,h.kl⟩⟩

def StepOne (x u r t l : Fin m) : Fin 6 → Fin m := ![x,u,r,t,l,l]
def StepTwo (x r u t k l : Fin m) : Fin 6 → Fin m := ![x,r,u,t,k,l]

theorem Shift.five (h : Shift (StepOne x u r t l) W Z) (hf : Fork W x u r)
    (hn : ¬FitsCells W x r u t) (hl : FitsCells W x r u l) (ht : Edge W t l) :
    Switch Z x u t ∨ Fork Z x t r ∨ Fork Z u t r := by
  have hh := h.grow (x := 0) (u := 1) (r := 2) (t := 3) (l := 4)
    (fork_iff.mpr hf) hn hl ht
  rw [fork_iff,fork_iff] at hh
  exact hh

theorem Shift.six (h : Shift (StepTwo x r u t k l) W Z)
    (he : Edge W x r) (hc : Corner W x r u t k l) :
    Attached Z x r u t ∧ ¬FitsCells Z x r u t :=
  h.touch (x := 0) (r := 1) (u := 2) (t := 3) (k := 4) (l := 5) he (corner_iff.mpr hc)

def Trio (x y r : Fin m) : Fin 6 → Fin m := ![x,y,r,r,r,r]
def Quad (x y r t : Fin m) : Fin 6 → Fin m := ![x,y,r,t,t,t]

theorem at_fork (h : Good (part W (Trio x y r))) (hx : Edge W x r) (hy : Edge W y r)
    (hd : defect W y x ≠ 0) : Fork W x y r :=
  fork_iff.mp ((h.fork (x := 1) (u := 0) (r := 2) hy hx hd).swap)

theorem at_line (h : Good (part W (Trio x y r))) (he : Edge W x r)
    (hd : defect W y x ≠ 0) (hn : ¬Edge W y r) : defect W y r ≠ 0 :=
  fun hz => hd ((h.same (x := 0) (u := 2) (y := 1) (h.absent hd) hn he).trans hz)

theorem at_fits (h : Good (part W (Quad x y r t))) (hf : Fork W x y r)
    (hx : Edge W x t) (hy : Edge W y t) : FitsCells W x r y t :=
  h.fits (x := 0) (u := 1) (r := 2) (t := 3) (fork_iff.mpr hf) hx hy

theorem at_violation (h : Good (part W (StepOne x u r t y))) (hf : Fork W x y r)
    (hd : defect W y u ≠ 0) (hn : ¬FitsCells W x r u t) (he : Edge W y t)
    (hp : Attached W x r u t) : ¬(Edge W u t ↔ Edge W u r ∧ Edge W x t) :=
  h.violation (x := 0) (u := 1) (r := 2) (t := 3) (y := 4)
    (fork_iff.mpr hf) hd hn he hp

end Rank2.Expose.Play

