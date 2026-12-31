import Rank2.Large.SetOps
import Rank2.Large.Perform

/-! Recover an actual regular point from the first failed check,
insert it on disjoint labels, and charge the scan which constructs
the new support mask. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
  {Q : Matrix t.Z t.Y K} {S : Finset (Fin m)} {o : Option (Finset (Fin m))}

def pointCost (P : Program d m s q c I J C U B) :=
  Site.pointWork P.z P.n P.w P.kernels.N s (Fintype.card (Measure.Width C U)) P.kernels.r + Position.setCost P.z

def pointPeak (P : Program d m s q c I J C U B) (b : ℕ) :=
  Site.pointPeak P.diagram P.kernels.P d b (P.viewBound b) P.z P.n P.H P.H' b P.kernels.N

def inputs (v : View m I J C U) : Code (Screen d m s q I J C U B v)
    (v.site.Payload d s (Measure.Width C U)) :=
  .pair (.seq .snd .fst)
    (.pair (.seq .snd (.seq .snd .fst))
      (.pair (.seq .snd (.seq .snd (.seq .snd .fst)))
        (.seq .fst (.seq .snd (.seq .fst (.seq .fst .snd))))))

def insertPoint (v : View m I J C U) : Code (Both (Screen d m s q I J C U B v) (Point m))
    (Desk d m s q I J C U B) :=
  .pair (.pair (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst .fst)))) .snd)
    (.seq .fst (.seq .fst (.seq .fst .snd)))) (.seq .fst (.seq .fst .snd))

def updatePoint (P : Program d m s q c I J C U B) (v : View m I J C U) (S : Finset (Fin m)) :
    Code (Screen d m s q I J C U B v) (Desk d m s q I J C U B) :=
  .keep (.seq (.pair (.seq .fst (.seq .fst (.seq .fst .snd)))
    (.seq (inputs v) (Site.obtainPoint P.block P.aligner P.kernels.tester v.site S)))
      (Position.set S)) (insertPoint v)

omit [Fintype B] [Online.Address B] in
theorem updatePoint_ok (he : Equipped P M g b z D A)
    (ht : t.Sound P M g b D A i) (hx : Position D M.S t.W x g b j P.batchSize)
    (hw : Window D t.site t.W x t.front t.back Q)
    (hr : (D.atSite t.site t.back x Q).Ready g (P.currentBound b) P.n)
    (hf : Found P D i x t y Q (some S)) :
    ∃ x', Position D M.S (t.W ∪ S) x' g b (j+1) P.batchSize ∧
      Meets ((updatePoint P t.toView S).run (height g) (screen P z D i x t y Q))
        (desk P z D i x' t y) (pointCost P) (pointPeak P b) := by
  rw [Found,Site.Discovered] at hf
  have hs := (Nat.mul_le_mul_right 2 hf.2.1).trans he.fits.merge
  obtain ⟨u,hu,hu',h₁⟩ := Site.obtain_ok P.block P.aligner P.kernels.tester he.alphabet
    (hr.raise (P.lower_current b)) he.right ht.right
    ((ht.short he).mono (P.lower_view b)) hs he.fits.contact he.fits.contact_bound le_rfl hf.2.2
  have hd := Disjoint.mono_left hf.1 (ht.independent he)
  let x' := x + inflate S u
  have h₂ : Meets ((inputs t.toView).run (height g) (screen P z D i x t y Q))
      (t.measured P D i,z,(D.atSite t.site t.back x Q).frame,t.right.tape)
      0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Meets ((Code.seq .fst (.seq .fst (.seq .fst .snd)) :
      Code (Screen d m s q I J C U B t.toView) _).run (height g)
      (screen P z D i x t y Q)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Meets ((insertPoint t.toView).run (height g)
      (screen P z D i x t y Q,x')) (desk P z D i x' t y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ := keep_meets
    (seq_meets (pair_meets h₃ (seq_meets h₂ h₁)) (Position.set_ok hx.within hd u g
      (show S.card ≤ P.z by omega))) h₄
  simp only [Nat.zero_add,Nat.add_zero,Nat.zero_max,Nat.max_zero] at h₅
  exact ⟨x',hx.advance he.alphabet hw (ht.transfer he).2.2 hu hu'
    (hf.1.trans ht.groups.sub) hd hf.2.1,h₅⟩

variable {E : Wire}
def combine (S W : Finset (Fin m)) : Flow E E (Finset (Fin m)) :=
  PutMask.union S W

theorem combine_ok (S W : Finset (Fin m)) (g : Gauge K) (u : E K) :
    Flow.Holds (combine S W) (height g) u u (S ∪ W) (m*26) 0 := by
  simpa only [combine,Fintype.card_fin] using PutMask.union_ok S W (height g) u

end Rank2.Large.Trial
