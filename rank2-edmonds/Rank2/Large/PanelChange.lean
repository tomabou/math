import Rank2.Large.Slide

/-! Once a panel is certified, replacing that projection leaves
all batch dictionaries and accumulated equations in place. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}

def refresh (P : Program d m s q c I J C U B) (v : View m I J C U) (i : Fin c) :
    Flow (Desk d m s q I J C U B) (Desk d m s q I J C U B) (View m I J C U) :=
  (Control.restart P v i).withData
    (.pair (.seq .fst (.seq .fst (.seq .fst .fst))) (.seq .snd .fst))
    (fun _ => .pair (.seq .fst .fst) (.pair .snd (.seq .fst (.seq .snd .snd))))

def refreshPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  roof P.kernels.N P.F P.G b 6

omit [Fintype B] [Online.Address J] [Online.Address C] [Online.Address B] in
theorem refresh_ok (he : Equipped P M g b z D A)
    (ht : t.Sound P M g b D A i) (hy : y.Sound P g b D t)
    (i' : Fin c) (x : Fin m → K) :
    ∃ t', Next t t' y y ∧ t'.W = t.W ∧ t'.Sound P M g b D A i' ∧ y.Sound P g b D t' ∧
      Flow.Holds (refresh P t.toView i') (height g) (desk P z D i x t y)
        (desk P z D i' x t' y) t'.toView (10*P.W) (refreshPeak P b) := by
  obtain ⟨T,Q,ht',h⟩ := Control.restart_ok ht he i'
  let t' := t.replacePanel T Q
  have h₁ : Meets ((Code.pair (.seq .fst (.seq .fst (.seq .fst .fst))) (.seq .snd .fst) :
      Code (Desk d m s q I J C U B) _).run (height g) (desk P z D i x t y))
      (D.L,t.tape P D i) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.pair (.seq .fst .fst) (.pair .snd (.seq .fst (.seq .snd .snd))) :
      Code (Both (Desk d m s q I J C U B) (Control.Tape m s I J C U)) _).run (height g)
      (desk P z D i x t y,t'.tape P D i')) (desk P z D i' x t' y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨t',⟨⟨Subset.rfl,Subset.rfl,Subset.rfl,.refl _⟩,.refl _⟩,rfl,ht',?_,?_⟩
  · exact ⟨hy.bank,hy.levels⟩
  exact (h.withData (g := fun _ => .pair (.seq .fst .fst)
    (.pair .snd (.seq .fst (.seq .snd .snd)))) h₁ h₂).weaken (by omega) (by unfold refreshPeak; omega)

end Rank2.Large.Trial
