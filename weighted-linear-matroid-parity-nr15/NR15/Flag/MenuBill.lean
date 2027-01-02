import NR15.Flag.MenuIssue
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {q : ι → Issue F} (h₀ : Budget T)
    (p₀ : ∀ i c, (effort (script (q i) c):ℝ) ≤ T i)
include p₀ h₀

theorem paid_deck : Paid F q (deck ∘ q) T := by
  have n₀ : ∀ i, ((q i).1.1.2.2:ℝ) ≤ T i := by
    intro i
    apply le_trans _ (p₀ i false)
    rw [effort_eq]
    exact Nat.cast_le.mpr (Nat.le_add_left _ _)
  have f := (Fixed.var (X:=Issue F) (F:=F)).fst.fst.snd.snd
  have r : Paid F q (fun i => sectionOf (q i).1.1) T :=
    (f.paid q h₀).pair
      (f.payTab (base:=fun x : Issue F => x.1.1.1.1 0)
        (f:=fun x : Issue F × ℕ => x.1.1.1.1.1 (x.1.1.1.2.1+x.2)) (by circuit) (by circuit) q h₀ n₀)
  have y : Paid F q (fun i => atPage (q i).1.1) T :=
    (f.paid q h₀).pair
      (f.payTab (base:=fun x : Issue F => x.1.1.1.2 0)
        (f:=fun x : Issue F × ℕ => x.1.1.1.1.2 (x.1.1.1.2.1+x.2)) (by circuit) (by circuit) q h₀ n₀)
  have g := (Fixed.var (X:=Issue F) (F:=F)).paid q h₀
  have e (c : Bool) : Paid F q (fun i => recipe (script (q i) c)) T :=
    (y.pair (g.snd.snd.fst.pair ((Fixed.bit c).paid q h₀))).seq
      (paid (q:=fun i => script (q i) c) h₀ (fun i => p₀ i c))
  exact (g.fst.snd.pair (r.pair (g.snd.fst.pair g.snd.snd.fst))).pair
    (g.snd.snd.snd.pair ((e false).pair (e true)))

end NR15.Flag.Aux.Station.Menu

