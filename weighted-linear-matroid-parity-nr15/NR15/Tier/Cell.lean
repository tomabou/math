import NR15.Tier.StudyEntry
import NR15.Tier.TinyTiers
/-! One weighted cell. The only program input is the hand of
actual pair IDs and shared arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew NR53.Wedge NR53.Branched NR15.Root.Tags NR53.Front
open Finset Matrix SignedTerminal NR15.Digit
open NR15.Tier.Wire.Reader (Computed Source Shelved prices)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}

structure Cell (F : Type) [Field F] [DecidableEq F] where
  x : Hand F
  n : ℕ
  X : Cabinet F
  ρ : Fin n → Fin n
  j : Fin n
  f : Axis x ↪ Fin n
  C : Matrix (Fin n) (Fin n) F
  Y : Matrix (Fin n) (Fin n) F
  u : Fin n → Fin n → F
  W : Fin n → Fin n → F
  raw : Selection (pairs x) → Channel F (Fin n)
  site : Site x X ρ j f
  source : Wire.Reader.Source X ρ C u
  values : Computed X ρ C u Y W
  shelved : Shelved X ρ C
  screen : Screen x j f (Wire.Reader.prices n X) values.alt W raw

namespace Cell
variable (d : Cell F)
abbrev Z := d.Y.submatrix d.f d.f
abbrev localLabels (y : Output) := labels (pairs d.x) y

theorem joins : Aligned d.x d.Z := aligned d.site d.values

theorem repaired : Priced d.x := d.site.ready d.source d.values d.shelved
theorem bright (l : 0 < rows d.x) : Positive d.x d.Z :=
  d.site.positive d.values d.screen d.repaired l

theorem cap : changed d.x ≤ 4*rows d.x+3 := d.site.change_bound d.values d.shelved

structure Result (y : Output) (s : Saved F) : Prop where
  length : y.1 = 2*pairs d.x
  sparse : ∀ i : Fin y.1, (y.2 i.val).1 ≤ 2*rows d.x+2
  records : slips s = ledger d.x y
  compact : Compact d.x s y.1
  size : (palette s).1.1 ≤ 17*(rows d.x+1)
  tiers : Tiers F d.raw Finset.card (d.localLabels y)
  arms : ∀ i, d.localLabels y i ≠ ∅ →
    ∃ c : F, c ≠ 0 ∧ ∀ k : Axis d.x, query d.x s i.val (spot d.x k) =
      c * response (coord F d.j) (d.raw (d.localLabels y i)) (d.f k)

theorem basic (z : rows d.x = 0) : d.Result tiny (smallSave d.x) := by
  have v := d.site.tiny d.shelved z
  refine ⟨by rw [v];rfl,?_,rfl,tiny_compact v,?_,d.screen.tiny_tiers v,
    d.screen.small_read v d.site z⟩
  · intro i
    change Fin 2 at i
    dsimp only [tiny]
    rw [tab_in _ _ i.isLt]
    split <;> omega
  change 2 ≤ 17*(rows d.x+1)
  omega

theorem produced (r : Passes F σ) (l : 0 < rows d.x)
    (y : Output) (h : ((d.bright l).test r).Correct y) :
    d.Result y (save d.x y) ∧ Profile d.x d.Z y := by
  obtain ⟨T,t⟩ := d.screen.trials
  have u := d.site.column_eq d.values
  have w (i k) (g : d.W (d.f i) k ≠ 0) : k ∈ Set.range d.f :=
    (d.site.original k).mpr ((d.values.owner _ _ g).trans (d.site.member i))
  have e := d.screen.displayed t (d.bright l) r h u w d.values.injective
  have om : ∀ V, Response F (check d.x d.Z (column d.x) V) (T V) := u.symm ▸ t.line
  have p := (d.bright l).profile r h d.joins om
  have m := d.screen.total e
  rw [Fintype.card_fin] at m
  exact ⟨⟨m,h.small,rfl,p.compact,p.common_bound d.cap,d.screen.tiers e,
    fun i _ => d.site.recover_edit d.values d.screen t p i⟩,p⟩

theorem quotient (d : Cell F) (l : 0 < rows d.x) :
    let t := (d.bright l).task
    Chart.Quotient (Phase.physical t.x t.a) t.seed d.Z :=
  Chart.Quotient.pack (t:=Sector.array (data d.x))
    (d.site.quotient d.source d.values d.shelved) d.repaired.sheet l


def job (l : 0 < rows d.x) : SignedTerminal.Job F where
  t := (d.bright l).task
  d := needle d.x
  C := d.Z
  unique := (d.bright l).unique
  alt := (d.bright l).standard.choose_spec.alt
  same := (d.bright l).standard.choose_spec.same
  represents := (d.bright l).standard.choose_spec.represents
  mono := (d.bright l).mono
  initial := d.quotient l

variable (r : Passes F σ) (s : SignedTerminal.Solver r)

def output : Output :=
  if h : 0 < rows d.x then s.run (d.job h) else tiny

def finish : Saved F := if 0 < rows d.x then save d.x (d.output r s) else smallSave d.x

theorem proof : d.Result (d.output r s) (d.finish r s) := by
  by_cases h : 0 < rows d.x
  · rw [finish,ite_eq_left h,output,dite_eq_left h]
    exact (d.produced r h _ (s.spec (d.job h))).1
  rw [finish,ite_eq_right h,output,dite_eq_right h]
  exact d.basic (Nat.eq_zero_of_not_pos h)

end Cell
end NR15.Tier.Deal
