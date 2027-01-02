import NR15.Root.HaulAsk

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Haul
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Stroll.Place I F}

open Stroll WP.Wire
variable {kit : Gate.Track.Kit} {level : Gate.Track.Level} {u₀ : Gate.Spec}
    {cache cache' : Gate.Track.Cache F} {rep : Gate.Horizon.Report F}
    {D' : Port.Factors F} {β : Bool}

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

variable {p₃ q₃ p₄ q₄ k₂ : ℕ} {x₂ x₃ : Stroll.Place I F}
abbrev Rejected (b : Place I F) (v : Desk F) :=
  ∀ j < Gate.tests b.d.1, Gate.denied (panel b.c) (ink v b.c) b.d.1 j

theorem classify (q : Reply kit a b₀ v p₀ q₀ P i rep m) :
    (i = 0 ∧ P = ∅ ∧ Rejected b₀ v) ∨
    ∃ j < Gate.tests b₀.d.1, i = j+1 ∧
      (∀ k < j, Gate.denied (panel b₀.c) (ink v b₀.c) b₀.d.1 k) ∧
      Best (Gate.rows (Gate.keep (panel b₀.c) rep.2.1.2))
        (Gate.task (Gate.keep (panel b₀.c) rep.2.1.2) (ink v b₀.c) b₀.d.1 j) P := by
  rcases q.found.chosen.correct with z|⟨j,p,rfl,f,_⟩
  · exact .inl z
  rcases q.small.correct with ⟨h,_⟩|⟨k,_,e,_,y⟩
  · exact (Nat.succ_ne_zero _ h).elim
  obtain rfl := Nat.succ.inj e
  exact .inr ⟨j,p,rfl,f,y⟩

theorem serial (p : Gate.tests a.d.1 ≤ j) (z : j < Gate.tests b₀.d.1)
    (f : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (y : Reply kit a b₀ v p₀ q₀ P (j+1) rep m) :
    decision rep = j+1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,rg,x,q,s,_⟩ := f.choose p z
  obtain ⟨_,_,_,k⟩ := rg.find x q
  rw [y.result,(k.transfer s.motion.stride.past).result]

theorem correct (f : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (x : blank a) (y : Reply kit a b₀ v p₀ q₀ P i rep m) :
    decision rep = i := by
  rcases classify y with ⟨rfl,_⟩|⟨j,t,rfl,_⟩
  · rw [y.result];rfl
  exact serial (by rw [x.1];exact Nat.zero_le _) t f y

theorem spent_out (w : Good K h ρ ι χ U W N permit v a) :
    (deck a.c).1.1 = 0 ↔ a.S = ∅ := by
  refine ⟨w.rack.packed.stop,?_⟩
  intro m
  by_contra z
  obtain ⟨i,u⟩ := w.rack.packed.tip (Nat.pos_of_ne_zero z)
  have t := (active u).mono u.inside
  exact t.ne_empty m

end NR15.Root.Haul
