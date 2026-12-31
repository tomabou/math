import Rank2.Large.Observations

/-! Search on a single current observation, replacing only the
layer data and preserving the entire frame for point recovery. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J] [DecidableEq B]
  [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
  {Q : Matrix t.Z t.Y K} {S : Finset (Fin m)} {o : Option (Finset (Fin m))}

def searchCost (P : Program d m s q c I J C U B) :=
  Site.searchCost P.kernels P.w P.k (Fintype.card (Measure.Width C U)) (Fintype.card B) q

def searchPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  Site.wall P.kernels P.n P.H P.H' b (P.viewBound b) (P.level b) q

def watch (v : View m I J C U) :
    Code (Screen d m s q I J C U B v)
      (v.site.Gate d s B (AddrSet (Line m) I) (Measure.Width C U) q) :=
  .pair (.seq .fst (.seq .snd (.seq .snd .snd))) .snd

def replaceLevels (v : View m I J C U) :
    Code (Both (Screen d m s q I J C U B v) (Layers.Tape B (AddrSet (Line m) I) m s q))
      (Screen d m s q I J C U B v) :=
  .pair
    (.pair (.seq .fst (.seq .fst .fst))
      (.pair (.seq .fst (.seq .fst (.seq .snd .fst)))
        (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .snd .fst)))) .snd)))
    (.seq .fst .snd)

def perform (P : Program d m s q c I J C U B) (v : View m I J C U) (r : Slots m q J B) :
    Flow (Screen d m s q I J C U B v) (Screen d m s q I J C U B v)
      (Slots m q J B × Option (Finset (Fin m))) :=
  ((Site.search P.block P.kernels v.site P.batches v.p r.marks (Measure.Width C U)
    r.masks).withData (watch v) (fun _ => replaceLevels v)).map fun r' => (⟨r.marks,r'.1⟩,r'.2)

def Found (P : Program d m s q c I J C U B) (D : Instance m I J K)
    (i : Fin c) (x : Fin m → K) (t : Control m s I J C U K) (y : History m s q I J B K)
    (Q : Matrix t.Z t.Y K) (o : Option (Finset (Fin m))) :=
  Site.Discovered t.p (t.measured P D i) (D.atSite t.site t.back x Q).center
    (D.atSite t.site t.back x Q).right (Layers.common y.levels) P.batchSize o


theorem perform_ok (he : Equipped P M g b z D A)
    (ht : t.Sound P M g b D A i) (hy : y.Sound P g b D t) (hw : t.site.W.card ≤ P.maximum)
    (hr : (D.atSite t.site t.back x Q).Ready g (P.currentBound b) P.n) :
    ∃ y' o, History.Next y y' ∧ y'.Sound P g b D t ∧ Found P D i x t y' Q o ∧
      Flow.Holds (perform P t.toView y.slots) (height g)
        (screen P z D i x t y Q) (screen P z D i x t y' Q) (y'.slots,o)
        (searchCost P + P.historyCost (request P t.toView) (request P t.toView) y y')
        (searchPeak P b) := by
  have hcap := ht.capacity he hr
  have hroom := Site.RightRoom.of_bank (c := P.batches) (x := D.atSite t.site t.back x Q)
    hy.bank ht.groups.valid (ht.right_size he hw)
  obtain ⟨l,o,hl,hs,hf,h₁⟩ := Site.search_ok P.block he.fits.reach he.kernel hcap hroom hy.levels
  let y' : History m s q I J B K := ⟨y.marks,y.bank,l⟩
  have h₂ : Meets ((watch t.toView).run (height g) (screen P z D i x t y Q))
      (Layers.tape y.levels,(D.atSite t.site t.back x Q).job (t.measured P D i) z 0)
      0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((replaceLevels t.toView).run (height g)
      (screen P z D i x t y Q,Layers.tape l)) (screen P z D i x t y' Q)
      0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ := (h₁.withData (g := fun _ => replaceLevels t.toView) h₂ h₃).map
    (fun r' => ((⟨y.marks,r'.1⟩ : Slots m q J B),r'.2))
  simp only [Nat.zero_add,Nat.add_zero,Nat.zero_max,Nat.max_zero] at h₄
  refine ⟨y',o,⟨fun _ => Subset.rfl,hl⟩,⟨hy.bank,hs⟩,hf,?_⟩
  dsimp only [Program.historyCost,y']
  rw [Bank.fee_self,Nat.zero_add]
  exact h₄

end Rank2.Large.Trial
