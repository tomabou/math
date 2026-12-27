import WLMI.Height.Start
import WLMI.Height.Guards

/-!
# The guarded transitions retain the original probability bounds

Use the same random events as for the original transition. A supplied
hint is allowed to be wrong. Only the chart used for the returned memo
has to pass the support test.
-/
noncomputable section
namespace WLMI.Height
open Matrix Function WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.LV

variable {K S : Type} [Field K] [DecidableEq K] [Fintype S]
  {n m r t : ℕ} {v : S → K} {A : Family K (n+m)} {P : Pack K (n+m) r}
  {D : Family K n} {w : Wt (n+m)} {a h : Colors (n+m)} {d : Memo n} {L C E M δ : ℝ}

omit [DecidableEq K] in
theorem initialGate {A B : Mat K r n} {f : Fin r → Fin n} (hv : Injective v)
    (ha : Reduce.Coordinates A f) (hb : Reduce.Coordinates B f) :
    Usually (Fintype.card S) (fun y : Vec S n =>
      (Skin.total A B (v ∘ y)).det ≠ 0 ∧ (Skin.window A B (v ∘ y)).det ≠ 0) n :=
  (Skin.likely hv ha hb).map (fun _ hd => ⟨Skin.window_ok hd,hd⟩)

theorem denseProjection (hv : Injective v) (ha : law A (pick a)) :
    Usually (Fintype.card S) (fun y : Vec S (n+m) =>
      (gross A (v ∘ y)).det ≠ 0 ∧ Protected A (Flag.quotient A (v ∘ y)) a)
      (firstRisk n m) := by
  have hh := projected_ok hv ((label_pick (slot n m) A a).mpr ha)
  apply (hh.pull (Equiv.arrowCongr (slot n m).symm (Equiv.refl S))).map
  intro y hy
  rw [Flag.quotient_eq]
  refine ⟨?_,hy.2⟩
  rw [← det_submatrix_equiv_self (slot n m),← gross_label]
  exact hy.1

theorem wideProjection (hv : Injective v) (ha : law (view P) (pick a)) :
    Usually (Fintype.card S) (fun y : Vec S (n+m) =>
      (gross (view P) (v ∘ y)).det ≠ 0 ∧
      Protected (view P) (view (Skin.first P (v ∘ y))) a)
      (firstRisk n m) := by
  apply (denseProjection (n:=n) (m:=m) hv ha).map
  rintro y ⟨hd,hy⟩
  rw [Skin.first_eq hd]
  exact ⟨hd,hy⟩

theorem denseLift (hv : Injective v) (hsz : m+m < Fintype.card S)
    (ha : law A (pick a)) (hs : Protected A D a)
    (hy : Success (law D) (headV w) (headV a) (headV h) d L E M)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ δ)
    (hm : C * Fintype.card (Color (Fin n)) ≤ M) :
    Usually (Fintype.card S) (fun y : Vec S m =>
      DenseGate A d (v ∘ y) ∧
      Worked A w a h (pivotNote A d w h C E (v ∘ y)) (max L δ) (E+2*δ) (C-(E+2*δ)))
      (lastRisk n m) := by
  have hex := project_exchange hv
    (by simpa using hsz : Fintype.card (Fin m) + Fintype.card (Fin m) < Fintype.card S)
    (divide A)
  rw [lastRisk,two_mul (risk (Fin n) (Fin m))]
  apply ((reliable hv (hs.sub hy.selected)).and (reliable hv (hs.sub hs.basis))).map
  rintro y ⟨hu,hq⟩
  have hp := hs.transport hex hy.valid.face hy.valid.live hy.basis
  refine ⟨DenseGate.ofReliable hu hp hy.units.1.lo,?_⟩
  apply worked_divide
  unfold pivotNote
  rw [← shade_eq]
  refine reinstated_ok ((label_pick ..).mpr ha) hs hex hy hu
    (rates_eq hu _) (lookup_eq hy.valid.flat) (fun _ => ⟨_,hq⟩)
    ?_ hc he hd hw hm
  intro hh
  have he' : headV (n:=n) (m:=m) h = headV (n:=n) (m:=m) a :=
    congrArg (fun b => (headV (n:=n) (m:=m) b)) (funext fun i => by
      simpa using congrFun hh ((slot n m).symm i))
  rw [he']
  exact rates_eq hq _

theorem wideLift (T : Lens K (n+m) r t) (i : Fin (n+m))
    (hv : Injective v) (hsz : m+m < Fintype.card S)
    (ha : law (view P) (pick a)) (hs : Protected (view P) D a)
    (hy : Success (law D) (headV w) (headV a) (headV h) d L E M)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hd : 0 ≤ δ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ δ)
    (hm : C * Fintype.card (Color (Fin n)) ≤ M) :
    Usually (Fintype.card S) (fun y : Vec S m =>
      WideGate T i P d (v ∘ y) ∧
      Worked (view P) w a h (unpack (rise T i P d w h C E (v ∘ y)))
        (max L δ) (E+2*δ) (C-(E+2*δ))) (lastRisk n m) := by
  have hex := project_exchange hv
    (by simpa using hsz : Fintype.card (Fin m) + Fintype.card (Fin m) < Fintype.card S)
    (divide (view P))
  rw [lastRisk,two_mul (risk (Fin n) (Fin m))]
  apply ((reliable hv (hs.sub hy.selected)).and (reliable hv (hs.sub hs.basis))).map
  rintro y ⟨hu,hq⟩
  have hl := hs.transport hex hy.valid.face hy.valid.live hy.basis
  refine ⟨WideGate.ofReliable hu hl hy.units.1.lo,?_⟩
  unfold rise
  rw [shape_eq T i w C _ hu hl hy.units.1.lo]
  apply worked_divide
  rw [← shade_eq]
  refine reinstated_ok ((label_pick ..).mpr ha) hs hex hy hu
    (rates_eq hu _) (lookup_eq hy.valid.flat) (fun _ => ⟨_,hq⟩)
    ?_ hc he hd hw hm
  intro hh
  have he' : headV (n:=n) (m:=m) h = headV (n:=n) (m:=m) a :=
    congrArg (fun b => (headV (n:=n) (m:=m) b)) (funext fun i => by
      simpa using congrFun hh ((slot n m).symm i))
  rw [he',see_ok T (Board.placed i (regular hq)),plan_eq i (regular hq)]
  exact rates_eq hq _

omit [DecidableEq K] in
theorem wideKeep (hv : Injective v) {Z : Panel K (n+m) r}
    (hu : Worked (view P) w a h (unpack Z) L E M) :
    Usually (Fintype.card S) (fun y : Vec S (n+m) =>
      (gross Z.1.showA (v ∘ y)).det ≠ 0 ∧
      Worked (view P) w a h (showCut (narrow Z (v ∘ y))) L E M) (n+m) := by
  have hh := gross_ok hv hu.live
  rw [Fintype.card_fin] at hh
  apply hh.map
  intro y hy
  refine ⟨hy,?_⟩
  have hn : law (view (Z.1.rebase (v ∘ y))) = law Z.1.showA := by
    rw [Board.rebase_ok hy]
    funext f
    apply propext
    rw [law,law,num_mul,det_nonsing_inv,Ring.inverse_eq_inv]
    exact ⟨right_ne_zero_of_mul,mul_ne_zero (inv_ne_zero hy)⟩
  simp only [Worked,showCut,narrow,hn]
  exact hu

end WLMI.Height
end
