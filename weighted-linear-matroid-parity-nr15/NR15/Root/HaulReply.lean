import NR15.Root.HaulQuestion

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
variable {k₁ : ℕ} {ω₁ : ℝ}

theorem run_question (u : v.1.2 + mass c + 1 ≤ n)
    (f : ask k₁ δ (command kit B v cache c d₀ p₀ q₀) rep ω₁)
    (q : ω₁ ≤ n)
    (r : Gate.tall (plan kit)+Gate.extent B+1 ≤ n) :
    (question F k₁ δ).Runs (query (bundle kit B v) cache c d₀ p₀ q₀)
      (rep,recover ((kit,B),cache,rep)) n := by
  have p := (Nat.succ_pos _).trans_le u
  let x := query (bundle kit B v) cache c d₀ p₀ q₀
  exact ⟨(x,rep),⟨rfl,command kit B v cache c d₀ p₀ q₀,run_issue u,ω₁,f,q,p⟩,
    ((x,rep),recover ((kit,B),cache,rep)),⟨rfl,rfl,r⟩,rfl,p⟩

def decision (rep : Gate.Horizon.Report F) := rep.1.1.1.2

def retry (kit : Kit) (B : Gate.Board) (cache : Cache F) (rep : Gate.Horizon.Report F) :=
  recover ((kit,B),cache,rep)

abbrev Reply (kit : Kit) (a b : Place I F) (v : Desk F) (p q : ℕ)
    (P : Finset ℕ) (i : ℕ) (rep : Gate.Horizon.Report F) (m : ℕ) :=
  Gate.Horizon.Useful (plan kit) (panel a.c) (panel b.c) (ink v a.c) (ink v b.c)
    b.d.1 (meter b.c b.d p q) P i rep m

variable (w : Reply kit a b₀ v p₀ q₀ P i rep m)
include w

theorem Reply.extent : rep.2.1.1 = mass b₀.c := by
  obtain ⟨_,_,_,z⟩ := w.found.through
  exact z

theorem Reply.crop : Gate.crop (panel b₀.c) rep.2.1.1 = panel b₀.c := by
  rw [w.extent];rfl

theorem Reply.current :
    Gate.Horizon.current (panel b₀.c) rep = Gate.keep (panel b₀.c) rep.2.1.2 := by
  rw [Gate.Horizon.current,w.crop]

theorem Reply.settled :
    Gate.Settled (panel b₀.c) (ink v b₀.c) rep.2.1.2 := by
  have a := w.found.settled
  rw [w.crop] at a
  exact a

theorem Reply.small :
    Gate.Chosen (Gate.keep (panel b₀.c) rep.2.1.2) (ink v b₀.c) b₀.d.1 P i rep.1.1 := by
  have a := w.found.small
  rw [w.crop] at a
  exact a

theorem Reply.result : decision rep = (Gate.progress b₀.d.1 i).2 :=
  congrArg Prod.snd w.found.chosen.result

end NR15.Root.Haul
