import NR15.Root.StrollId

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
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}

def center (s : Stack) (own : Mem ℕ) := own (s.2 0)
def heavy (paint : Mem Bool) (f : Mem ℕ) : Mem Bool :=
  fun i => paint i || decide (2 < f i)

def profile (s : Stack) (paint : Mem Bool) (own : Mem ℕ) :=
  let f := counts s own s.1
  ((center s own, decide (f (center s own) = s.1)),(Spine.picked s (heavy paint f)).1)

variable (o : Vault.Pointed ι Q s)
    (y₀ : Yard K h Q) (r₁ : Vault.Names ι h Q own)
include o y₀ r₁

theorem heavy_count (d : Vault.Paint ι χ Q paint) :
    (profile s paint own).2 = (rich h χ Q).card := by
  classical
  let f := counts s own s.1
  have y : Vault.Paint ι (fun x => heavy paint f (ι x)) Q (heavy paint f) := fun _ _ => rfl
  have r := length (o.picked y)
  have t : dark (fun x => heavy paint f (ι x)) Q = rich h χ Q := by
    ext x
    rw [Spine.dark,mem_filter,in_rich]
    refine and_congr_right ?_
    intro p
    simp only [heavy,Bool.or_eq_true,decide_eq_true_eq,d _ p,f,fork_count o y₀ r₁ p]
  rw [t] at r
  exact r

theorem profile_center (t : Q.Nonempty) :
    if (profile s paint own).1.2 then
      ∃ x, UnitStar h x Q ∧ (profile s paint own).1.1 = ι x
    else ¬ ∃ x, UnitStar h x Q := by
  obtain ⟨i,m,k⟩ := mem_image.mp (o.2.get (show 0 < s.1 by rw [length o];exact card_pos.mpr t))
  have p : h i ∈ Q := y₀.all _ m _ (y₀.idem _)
  have z : center s own = ι (h i) := by rw [center,←k,r₁ i m]
  simp only [profile,decide_eq_true_eq,z,count_id o y₀ r₁ p]
  rw [length o]
  split
  next u =>
    have d := eq_of_subset_of_card_le (filter_subset _ _) u.ge
    refine ⟨h i,⟨y₀.idem i,fun j => ⟨fun y => ?_,fun g => y₀.all _ m _ g⟩⟩,rfl⟩
    exact (mem_filter.mp (d.symm.subset y)).2
  next n =>
    rintro ⟨x,y⟩
    exact n (congrArg Finset.card (filter_true_of_mem fun j t =>
      ((y.2 _).mp t).trans ((y.2 _).mp m).symm))

end NR15.Root.Stroll
