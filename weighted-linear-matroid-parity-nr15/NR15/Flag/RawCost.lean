import NR15.Flag.RawProbes

/-! Uniform constant-time programs for physical probe coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F]
namespace Probe
open NR53.Phys.Bands NR15.Run NR15.Tier.Fold
variable [DecidableEq F] {X : Type}
    {w : X → Bank F} {r j i : X → ℕ}
    (h : Fixed F w) (p : Fixed F r) (a : Fixed F i) (b : Fixed F j)

include h p a b

theorem fixed_trialAt : Fixed F (fun x => trialAt (w x) (r x) (j x) (i x)) := by
  have q := p.inc (Fixed.num 1)
  have v := Slice.fixed_wage h.fst q b
  have u := Slice.fixed_wage h.fst q a
  have z := Slice.fixed_trial h.fst p a
  exact ((v.pair u).pair z).seq (show Fixed F (fun y : (ℤ × ℤ) × F =>
    if y.1.1 = y.1.2 then y.2 else 0) by circuit)

theorem fixed_pairAt : Fixed F (fun x => pairAt (w x) (r x) (i x) (j x)) := by
  have q := p.inc (Fixed.num 1)
  have j₀ := Level.fixed_label h.fst b q
  have i₀ := Level.fixed_label h.fst a q
  have v := (Slice.fixed_wage h.fst q a).plus (Slice.fixed_wage h.fst q b)
  have u := fixed_edgeAt (Level.fixed_count h.fst) h.snd a b
  exact ((i₀.pair j₀).pair (v.pair u)).seq
    (show Fixed F (fun y : (ℕ × ℕ) × ℤ × F =>
      if y.1.1 = y.1.2 then 0 else if y.2.1 = 0 then y.2.2 else 0) by circuit)

end Probe
end NR15.Flag.Ordered

