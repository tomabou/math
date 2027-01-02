import NR15.Root.DriveLoop

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Drive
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

open Haul
variable {a₀' : Place I F} {p' q' : ℕ} {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

variable (f₀ : Setup K h ρ ι χ U W N permit v a₀' a p' q' kit level ε X r k₁)

abbrev Seed (F : Type) := Start F × ℕ × ℕ
def seed (x : Seed F) : Metered F := (Haul.make x.1,x.2)
def run (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) (k : ℕ) :
    Job F (Seed F × ℕ) (Metered F) :=
  (Job.step (fun x : Seed F × ℕ => (seed x.1,x.2)) (by circuit)).seq
    ((attempt δ J k).loop Drive.live (by circuit))
def scan (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F)) (k : ℕ) :
    Job F (Seed F) (Metered F) :=
  (Job.step (fun x : Seed F => (x,fuel x.1.1.1.1)) (by circuit)).seq (Drive.run δ J k)
variable (run₀ : Running kit level (panel a₀'.c) (ink v a₀'.c) cache)
include f₀ run₀
theorem Setup.scan (δ : 0 < ε) (sound : TF.Sound F J) :
    ∃ x p q P i out m n t cache',
      March K h ρ ι χ U W N permit v a x p q ∧
      ChainEnd K h ρ ι χ U W N permit v kit a x p q i ∧
      Reply kit a₀' x v (p'+p) (q'+q) P i out m ∧
      Running kit level (panel a₀'.c) (ink v a₀'.c) cache' ∧
      (Drive.scan δ J k₁).Runs (((bundle kit (panel a₀'.c) v,cache),a.c),p',q')
        (pulse (pace kit v a₀' x p q cache') t false out,p',q') n ∧
      (n:ℝ) + escrow kit level cache' m ≤ balance kit level v a₀'.c cache +
        (rounds kit+1:ℝ) * amount kit level v X (p'+p) (q'+q) P + 1 := by

  obtain ⟨x,p,q,P,i,out,m,n,k,t,cache',z,h,y,s,path,l,w⟩ :=
    f₀.advance f₀.pause run₀ δ sound (Haul.empty F) (rounds kit) (by simp)
  simp only [zero_add] at h y path w
  have b : (pulse (pace kit v a₀' a 0 0 cache) 1 true (Haul.empty F),p',q') =
      seed (((bundle kit (panel a₀'.c) v,cache),a.c),p',q') := by
    unfold pace
    rw [f₀.clear]
    rfl
  rw [b] at path
  let start : Seed F := (((bundle kit (panel a₀'.c) v,cache),a.c),p',q')
  let r := (pulse (pace kit v a₀' x p q cache') t false out,p',q')
  have u : (n:ℝ) + 1 + escrow kit level cache' m ≤ balance kit level v a₀'.c cache +
      (rounds kit+1:ℝ)*amount kit level v X (p'+p) (q'+q) P + 1 := by linarith only [w]
  refine ⟨x,p,q,P,i,out,m,n+1,t,cache',z,h,y,s,
    ⟨(start,fuel kit),⟨rfl,Nat.succ_pos _⟩,(seed start,fuel kit),⟨rfl,Nat.succ_pos _⟩,
      rfl,n,k,path,l.trans (rounds_le kit),le_rfl⟩,?_⟩
  rw [Nat.cast_add_one]
  exact u


end NR15.Root.Drive
