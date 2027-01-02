import NR15.Root.StrollGoes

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
def barrier (v : Desk F) (rate : Rate) (t : ℕ) (c : Canvas F) (p q : ℕ) :=
  let y := peek v c
  t < toll rate (p+y.1.1) (q+y.2.2)

def extra (m : ℕ) (c : Canvas F) := (spent c).card + mass c + m + 1

structure Route (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (rate : Rate) (t p q : ℕ) (a b : Place I F) (r s : ℕ) : Prop where
  path : March K h ρ ι χ U W N permit v a b r s
  fee : toll rate (p+r) (q+s) ≤ t
  stop : b.S = ∅ ∨ barrier v rate t b.c (p+r) (q+s)

def Reached (δ : 0 < ε) (J : Job F (TF.Request F) (Loom.Package F))
    (v : Desk F) (rate : Rate) (t X p q : ℕ) (a b : Place I F) (r s : ℕ) :=
  ∃ n i z, Job.Path (forward δ J) more (jump v rate t a.c a.d p q true)
      (jump v rate t b.c b.d (p+r) (q+s) z) n i ∧
    more (jump v rate t b.c b.d (p+r) (q+s) z) = false ∧ i ≤ r+1 ∧
    (spent a.c).card + n ≤ extra v.1.2 b.c + work v.1.2 X r s

theorem Reached.done (a₀ : Decay.left h a.S a.V a.e < cap a.c)
    (p : p₁ ≤ Decay.left h a.S a.V a.e)
    (v₀ : Reached δ J v rate t X p₀ q₀ a b₀ p₁ q₁) :
    (stint δ J).Runs ((v,rate,t),span a.c a.d p₀ q₀)
      (span b₀.c b₀.d (p₀+p₁) (q₀+q₁))
      (extra v.1.2 b₀.c + work v.1.2 X p₁ q₁ + 1) := by
  obtain ⟨n,i,z,k,u,y,d⟩ := v₀
  exact (stint δ J).mono (run_stint k (by omega) u) (by omega)

theorem Reached.empty (p : (deck a.c).1.1 = 0) :
    Reached δ J v rate t X p₀ q₀ a a 0 0 :=
  ⟨0,0,true,.nil _,by simp [more,jump,span,p],by decide,by unfold extra;omega⟩

end NR15.Root.Stroll
