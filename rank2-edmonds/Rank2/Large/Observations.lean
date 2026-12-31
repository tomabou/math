import Rank2.Large.BeginControl
import Rank2.Large.BeginHistory

/-! A current observation consists of the measured terminal, the
small pivot frame and the zero predecessor chart. No ambient
resolvent is materialised. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U] [Fintype B] [Online.Address B]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
  {y y' y'' : History m s q I J B K} {v v' v'' : View m I J C U}
  {a a' a'' : Request m I B}
  {Q : Matrix t.Z t.Y K} {S : Finset (Fin m)} {o : Option (Finset (Fin m))}

abbrev Kit (d m : ℕ) (I J : Type) :=
  Both (Site.Context m I J) (Both (Point d) (Mat (Line m) (Line m)))

abbrev Desk (d m s q : ℕ) (I J C U B : Type) :=
  Both (Kit d m I J) (Both (Control.Tape m s I J C U) (History.Tape m s q I J B))

abbrev Screen (d m s q : ℕ) (I J C U B : Type) (v : View m I J C U) :=
  Both (Desk d m s q I J C U B) (v.site.Job d (Measure.Width C U))

def kit (z : Fin d → K) (D : Instance m I J K) (x : Fin m → K) : Kit d m I J K :=
  ((D.data,x),z,0)

def desk (P : Program d m s q c I J C U B) (z : Fin d → K) (D : Instance m I J K)
    (i : Fin c) (x : Fin m → K) (t : Control m s I J C U K) (y : History m s q I J B K) :
    Desk d m s q I J C U B K :=
  (kit z D x,t.tape P D i,y.tape)

def screen (P : Program d m s q c I J C U B) (z : Fin d → K) (D : Instance m I J K)
    (i : Fin c) (x : Fin m → K) (t : Control m s I J C U K) (y : History m s q I J B K)
    (Q : Matrix t.Z t.Y K) : Screen d m s q I J C U B t.toView K :=
  (desk P z D i x t y,(D.atSite t.site t.back x Q).job (t.measured P D i) z 0)

def observe (P : Program d m s q c I J C U B) (v : View m I J C U) :
    Code (Desk d m s q I J C U B) (v.site.Job d (Measure.Width C U)) :=
  .pair (.seq (.seq .snd (.seq .fst .snd)) Measure.render)
    (.pair (.seq .fst (.seq .snd .fst))
      (.pair (.seq (.seq .fst .fst) (Site.current P.block v.site))
        (.seq .fst (.seq .snd .snd))))

def Program.observeCost (P : Program d m s q c I J C U B) :=
  matCost (Fintype.card (Measure.Width C U)) (Fintype.card (Line m)) 6 + 21*P.w

omit [Fintype B] [Online.Address B] [Online.Address C] [Online.Address U] in
theorem observe_ok [DecidableEq U] (he : Ready P M g b z D)
    (ht : t.Sound P M g b D A i) (hx : Position D M.S t.W x g b j P.batchSize)
    (hj : j ≤ P.steps) (y : History m s q I J B K) :
    ∃ Q, Window D t.site t.W x t.front t.back Q ∧
      (D.atSite t.site t.back x Q).Ready g (P.currentBound b) P.n ∧
      Meets ((observe P t.toView).run (height g) (desk P z D i x t y))
        ((D.atSite t.site t.back x Q).job (t.measured P D i) z 0)
        P.observeCost (P.currentBound b) := by
  obtain ⟨Q,hQ,hr,h₁⟩ := Site.current_ok (α := t.site) P.block he.small hx.small he.two rfl
    hx.within hx.regular ht.left.chart ht.right.chart ((Control.size hx hj).trans he.fits.width_bound)
  have h₂ := Measure.render_ok t.images (t.chunk P D i) g
  let u := desk P z D i x t y
  have h₃ : Meets ((Code.seq .snd (.seq .fst .snd) : Code (Desk d m s q I J C U B) _).run
      (height g) u) (Dense.lift t.images,t.chunk P D i) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₄ : Meets ((Code.seq .fst (.seq .snd .fst) : Code (Desk d m s q I J C U B) _).run
      (height g) u) z 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₅ : Meets ((Code.seq .fst .fst : Code (Desk d m s q I J C U B) _).run
      (height g) u) (D.data,x) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₆ : Meets ((Code.seq .fst (.seq .snd .snd) : Code (Desk d m s q I J C U B) _).run
      (height g) u) (0 : Matrix (Line m) (Line m) K) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr' := pair_meets (seq_meets h₃ h₂) (pair_meets h₄ (pair_meets (seq_meets h₅ h₁) h₆))
  simp only [zero_add,Nat.zero_max,Nat.max_zero,add_zero] at hr'
  exact ⟨Q,hQ,hr,hr'⟩

end Rank2.Large.Trial
