import NR53.RoundsData
import NR53.LevelDirectory

/-! Every actual stack at round entry and immediately before exchange admits the same deterministic, bounded interval directory. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}

theorem key_sound {m p r : ℕ} {A : Mat F m p} {w : Fin p → ℤ} {J : Selection p}
    {S : Selection m} {L : Prices m r} {z : Depot F}
    (u : Branched.Ready A w J S L z) (b : anchored z) :
    Phys.Bands.Level.Sound z.1.1.1.1.1 (Branched.start z 0) := by
  obtain ⟨n,U,H,v₀,e₀,D,R,P,f,m,g,y⟩ := u
  unfold anchored at b
  rw [y.length] at b ⊢
  exact Phys.Bands.Level.sound y.stack.root.data b

variable (h : Starts x c) (v : Service k δ d) (e : 0 < δ)
include h v e

end NR53.Branched.Rounds
