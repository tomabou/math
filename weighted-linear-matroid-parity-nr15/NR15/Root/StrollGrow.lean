import NR15.Root.StrollReached

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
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


variable {a b₀ a₁' a₂' : Place I F}

variable {rate : Rate} {look : Look} {b₁ : Bool} {u₀ u₁ : ℕ}

theorem Reached.stuck (p : 0 < (deck a.c).1.1)
    (f : barrier v rate t a.c p₀ q₀)
    (x : touched a.c ≤ mass a.c) (y : (take a.c).1 ≤ v.1.2) :
    Reached δ J v rate t X p₀ q₀ a a 0 0 :=
  ⟨_,1,false,Job.Path.single (enabled p) (fails f (run_examine v a.c)),rfl,le_rfl,
    by unfold extra;omega⟩

theorem Reached.grow (s : 0 < (deck a.c).1.1)
    (p : toll rate (p₀+p₁) (q₀+q₁) ≤ t)
    (z : Event K h ρ ι χ U W v a b₀ p₁ q₁)
    (r : p₁ + 1 ≤ work v.1.2 X p₁ q₁)
    (d : (act δ J).Runs ((v,a.c),a.d,peek v a.c) (b₀.c,b₀.d)
      (touched a.c+work v.1.2 X p₁ q₁))
    (g : Reached δ J v rate t X (p₀+p₁) (q₀+q₁) b₀ a₁' p₂ q₂) :
    Reached δ J v rate t X p₀ q₀ a a₁' (p₁+p₂) (q₁+q₂) := by
  have y := z.info.1
  have y' := z.info.2
  have q : (take a.c).1+1 ≤ work v.1.2 X p₁ q₁ := (Nat.succ_le_succ y.ge).trans r

  have k : (forward δ J).Runs (jump v rate t a.c a.d p₀ q₀ true)
      (jump v rate t b₀.c b₀.d (p₀+p₁) (q₀+q₁) true) (touched a.c + work v.1.2 X p₁ q₁) := by
    have b : toll rate (p₀+(peek v a.c).1.1) (q₀+(peek v a.c).2.2) ≤ t := by rw [←y,←y'];exact p
    have e := goes b ((examine F).mono (run_examine v a.c)
      (by omega : touched a.c + (take a.c).1 + 1 ≤ touched a.c + work v.1.2 X p₁ q₁)) d
    rw [←y,←y'] at e
    exact e
  obtain ⟨n,i,b,x,l,u,h⟩ := g
  unfold Reached
  rw [←add_assoc p₀,←add_assoc q₀]
  exact ⟨_,_,b,.more (enabled s) k x,l,by have := z.pos;omega,
    by rw [work_add];have := z.dry;omega⟩

end NR15.Root.Stroll
