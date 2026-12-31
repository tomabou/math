import Rank2.Large.Couple
import Rank2.Large.ViewCost

/-! Updating the four dynamic projections. A successful row-panel
test can replace its last projection without touching the others. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype C] [Online.Address C] [Fintype U] [Online.Address U]
  [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  [DecidableEq C] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

namespace Control
variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}
variable {W : Finset (Fin m)}

def advance (P : Program d m s q c I J C U B) (M : Label m C)
    (v : View m I J C U) (W : Finset (Fin m)) :
    Flow (Tape m s I J C U) (Tape m s I J C U) (View m I J C U) :=
  let left := Residual.augment P.leftMM v.site.W (coords W) v.Y
  let right := Residual.augment P.rightMM v.site.W (coords W) v.Z
  let groups := v.p.guide P.keys M.tags v.F v.site.W (coords W)
  let patch := Chunks.extend v.site.W (coords W) v.panel
  (left.couple right Prod.mk).couple (groups.couple patch Prod.mk)
    (fun a e => ⟨W,a.1,a.2,e.1.2,e.1.1,e.2⟩)


theorem advance_ok (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A)
    (hw : t.W ⊆ W) :
    ∃ t' : Control m s I J C U K, t.toView.Next t'.toView ∧ t'.W = W ∧
      t'.Sound P M g b D A i ∧
      Flow.Holds (advance P M t.toView W) (height g)
        (t.tape P D i) (t'.tape P D i) t'.toView
        (P.checkCost + P.controlCost t.toView t'.toView) (P.checkPeak b) := by
  have hc : t.site.W ⊆ coords W := coords_le hw
  obtain ⟨L,Y,l,hY,hl,h₁⟩ := Residual.augment_spec he.left (V := ⊥) (P := t.front) (T := t.left) (J := t.Y)
    (by rw [bot_sup_eq]; exact ht.left) hc
  obtain ⟨R,Z,r,hZ,hr,h₂⟩ := Residual.augment_spec he.right (V := ⊥) (P := t.back) (T := t.right) (J := t.Z)
    (by rw [bot_sup_eq]; exact ht.right) hc
  rw [bot_sup_eq] at hl hr
  obtain ⟨F,p,X,hp,hF,hX,_,h₃⟩ := Zones.guide_ok ht.groups.toTrack he.indexed
    he.buckets ht.index he.fits.units he.fits.labels hc
  obtain ⟨J,Q,hQ,h₄⟩ := Chunks.extend_ok (Chunks.part_small he.small.1 he.two P.chunks i)
    he.fits.units he.fits.labels ht.patch hc
  let t' : Control m s I _ C U K := ⟨⟨W,Y,Z,p,F,J⟩,l,r,L,R,X,Q⟩
  refine ⟨t',⟨hc,hY,hZ,hp⟩,rfl,⟨hl,hr,hX,hF,hQ⟩,?_⟩
  refine Flow.Holds.weaken
    ((h₁.couple h₂ Prod.mk).couple (h₃.couple h₄ Prod.mk)
      (fun a e => (⟨W,a.1,a.2,e.1.2,e.1.1,e.2⟩ : View m I _ C U))) ?_ ?_
  · exact (P.control_step t.toView t'.toView).le
  · rw [max_self]
    exact le_rfl

def restart (P : Program d m s q c I J C U B) (v : View m I J C U) (i : Fin c) :
    Flow (Both (Mat I (Line m)) (Tape m s I J C U)) (Tape m s I J C U) (View m I J C U) :=
  ((Chunks.start P.full P.chunks i v.site.W).withData .fst
    (fun _ => .pair (.seq .fst (.seq .snd .fst))
      (.pair (.seq .fst (.seq .snd (.seq .snd .fst))) .snd))).map
      fun J => {v with panel := J}

def replacePanel (t : Control m s I J C U K) (J : Finset U) (Q : Matrix U U K) :=
  {t with panel := J, patch := Q}

omit [DecidableEq I] [DecidableEq J] [DecidableEq C] [Online.Address J] [Online.Address C] in
theorem restart_ok (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A) (i' : Fin c) :
    ∃ J Q, (t.replacePanel J Q).Sound P M g b D A i' ∧
      Flow.Holds (restart P t.toView i') (height g)
        (D.L,t.tape P D i) ((t.replacePanel J Q).tape P D i') (t.replacePanel J Q).toView
        (10*P.W) (roof P.kernels.N P.F P.G b 6) := by
  obtain ⟨J,Q,hQ,h₁⟩ := Chunks.start_ok P.full P.chunks i' he.small.1 he.two he.fits.units
    he.fits.labels t.site.W
  refine ⟨J,Q,⟨ht.left,ht.right,ht.index,ht.groups,hQ⟩,?_⟩
  unfold restart
  refine Flow.Holds.map (K := K) (h := height g) (a := J) (f := fun J => {t.toView with panel := J}) ?_
  refine Flow.Holds.weaken (Flow.Holds.withData h₁
    (t := 0) (b := 0) (k := 0) (c := 0) ?_ ?_) (by omega) (by omega)
  · exact ⟨rfl,le_rfl,le_rfl⟩
  · exact ⟨rfl,le_rfl,le_rfl⟩

end Control
end Rank2.Large.Trial
