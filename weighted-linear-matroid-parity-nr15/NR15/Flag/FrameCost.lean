import NR15.Flag.FrameContact
import NR15.Run.Compile

/-! The uniform scalar access programs are constant-time in the
NR53 array machine. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands
variable {x : Cabinet F} {d e : ℕ} {j : Fin N}


namespace Slice
variable [DecidableEq F] {X : Type} {a : X → Cabinet F} {t y u : X → ℕ}
   (g : Fixed F a) (s₀ : Fixed F t) (m : Fixed F y) (l : Fixed F u)

include g s₀ m in
theorem fixed_wage : Fixed F (fun x => wage (a x) (t x) (y x)) := by
  exact (Pile.fixed_cash (g.snd.get m) m (Level.fixed_label g m (.num 0))
    (g.fst.fst.fst.snd.get m)).minus
    (Pile.fixed_cash (Pile.fixed_slice (g.snd.get m) s₀) m
      (Level.fixed_label g m s₀) (.int 0))

include g s₀ m l in
theorem fixed_inside : Fixed F (fun x => inside (a x) (t x) (y x) (u x)) := by
  exact edge_cost (top_cost (Pile.fixed_slice (g.snd.get m) s₀)).snd.snd.snd m l

include g s₀ m in
theorem fixed_trial : Fixed F (fun x => trial (a x) (t x) (y x)) := by
  exact ((m.eq (Level.fixed_label g m s₀)).by_test (Fixed.lit 1) (Fixed.lit 0)).add
    (top_cost (Pile.fixed_slice (g.snd.get m) s₀)).snd.snd.fst

end Slice
end NR15.Flag.Ordered
