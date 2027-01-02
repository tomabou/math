import NR53.WideLabWindow
import NR53.SanderlingBuilt
import NR53.UncutIssued

/-! Arbitrary-horizon motion with an explicit source vector, which
can be a monochromatic external query. The bound does not depend on
the magnitude of the start price. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Source
open NR53 NR53.Branched NR53.Branched.Window NR53.Phys NR53.Phys.Uncut
open NR53.Front NR53.Front.Archive.Wide
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {I : Type*}
  {n K N s B : I → ℕ} {z : I → Cabinet F} {v : I → RankedGrid F} {d : I → Seed F}

theorem arbitrary (u : 0 < δ)
    (p : ∀ i, Extra.Prepared (n i) (z i) (v i))
    (q : ∀ i, Padding (z i).1.1.1.1.1.2 (n i) (K i) (N i) (s i))
    (r : ∀ i, Timeline.Track.Wide.Supported (n i) (z i) (d i) (K i) (B i))
    (l : ∀ i, N i ≤ B i) :
    ∃ Y : I → Cabinet F × Grid F,
      Paced F (fun i => (Uncut.arguments (z i) (n i) (K i) (N i) (s i) (v i),d i)) Y
        (fun i => Timeline.Track.Wide.price δ 6 (K i) (B i)) (fun i => logFactor (B i)) ∧
      ∀ i, (Y i).1 = thin (conclude (z i)) ∧
        (∀ a, Stored (close (conclude (z i)) a) (Y i).2) ∧
        litData (expose (Y i)) = litData (conclude (z i)).1.1 := by
  obtain ⟨j⟩ := issuer F
  obtain ⟨engine⟩ := Timeline.Track.Wide.numerical j u
  obtain ⟨Y,h,g⟩ := engine.commit u p q r l
  refine ⟨Y,h,fun i => ?_⟩
  obtain ⟨_,_,e⟩ := g i
  exact ⟨e.metadata,fun a => (reused e a).1,(reused e (fun _ => 0)).2⟩

end NR15.Flag.Source
