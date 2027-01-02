import NR15.Root.DisplaySpan

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable (u₀ : Span B Y z C Y' z' t m)
include u₀

omit u₀ in
theorem Printed.small (w : Printed K W ι χ m n z D) (h : l ≤ n) :
    Printed K W ι χ m l z D :=
  ⟨w.grade,w.scope,w.value,w.relay,fun _ d => w.mock _ (d.trans_le h)⟩

theorem Span.firm (f : Gate.Alight.Firm B D)
    (g : ∀ j ∈ Gate.cols C, j ∉ Gate.cols B →
      Colored (Gate.rows C) (Gate.hue C) (Gate.axis C D j) (Gate.ink C j))
    (s : ∀ i ∈ Gate.cols C, i ∉ Gate.cols B → ∀ j ∈ Gate.cols C, j ∉ Gate.cols B →
      Gate.family C i = Gate.family C j → Gate.ink C i = Gate.ink C j ∧
        ∀ k ∈ Gate.rows C, Gate.axis C D i k = Gate.axis C D j k) :
    Gate.Alight.Firm C D := by
  have z (i) (d : i ∈ Gate.cols B) (j) (v : j ∈ Gate.rows C) (h : j ∉ Gate.rows B) :
      Gate.axis C D i j = 0 :=
    Gate.triangle C D i (u₀.cols d) j v ((Gate.row.mp (Gate.sub _ d)).1.le.trans
      (le_of_not_gt (fun y => h (u₀.low _ v y))))

  constructor
  · intro j d
    by_cases v : j ∈ Gate.cols B
    · intro i a b
      have h : i ∈ Gate.rows B := by_contra fun c => b (z j v i a c)
      rw [u₀.old_axis v h] at b
      rw [u₀.old_hue h,u₀.old_ink v]
      exact f.pure j v i h b
    exact g j d v
  intro i d j q h
  by_cases v : i ∈ Gate.cols B
  · have p : j ∈ Gate.cols B := by_contra fun u => u₀.fresh _ v _ q u h
    rw [u₀.family _ (Gate.sub _ v),u₀.family _ (Gate.sub _ p)] at h
    obtain ⟨y,w⟩ := f.same _ v _ p h
    refine ⟨by rw [u₀.old_ink v,u₀.old_ink p,y],?_⟩
    intro k a
    by_cases b : k ∈ Gate.rows B
    · rw [u₀.old_axis v b,u₀.old_axis p b]; exact w k b
    rw [z _ v _ a b,z _ p _ a b]
  exact s _ d v _ q (fun c => u₀.fresh _ c _ d v h.symm) h

theorem Span.coherent (b : Coherent K W ι χ m z B)
    (g : Snapshot ι χ m z' e H V r C Y' l n) (d : Ground W e H (V ∩ H))
    (a : ∀ i ∈ Gate.cols C, i ∉ Gate.cols B → i ∈ plus r (V ∩ H)) :
    Coherent K W ι χ m z' C := by
  intro z₀ u D w
  have y := g.credit (Credit.refl.trans u (Nat.add_le_add_left g.short _))
  exact u₀.firm (b (u₀.credit.trans u (Nat.add_le_add_left u₀.bound _)) (w.small u₀.bound))
    (fun _ p v => y.pure d w (a _ p v))
    (fun _ p v _ q h => y.same d w (a _ p v) (a _ q h))

end NR15.Root.Display
