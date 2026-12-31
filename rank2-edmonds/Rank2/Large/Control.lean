import Rank2.Large.Program

/-! The trial moves one label set W and maintains two global quotient
dictionaries, two short bucket projections per colour and the current
true-row panel. A pivot mask is public metadata for subsequent code,
whereas the projection matrices are semantic data only. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Trial
open Matrix Finset Module Run Code Scheme Polynomial

variable {d m s q c b : ℕ} {I J C U B K : Type}
  [Fintype I] [Fintype J] [Fintype C] [Fintype U]
  [Field K] [DecidableEq U] {g : Gauge K} {z : Fin d → K}
  {D : Instance m I J K} {A : C × Bool → Matrix U (Line m) K}
  {P : Program d m s q c I J C U B} {M : Label m C}

structure View (m : ℕ) (I J C U : Type) where
  W : Finset (Fin m)
  Y : Finset I
  Z : Finset J
  p : Zones (Fin m)
  F : C × Bool → Finset U
  panel : Finset U

namespace View

def site (v : View m I J C U) : Site m I J := ⟨coords v.W,v.Y,v.Z⟩

structure Next (v v' : View m I J C U) : Prop where
  coords : v.site.W ⊆ v'.site.W
  left : v.Y ⊆ v'.Y
  right : v.Z ⊆ v'.Z
  zones : v.p.Later v'.p

variable {v v' v'' : View m I J C U}

omit [Fintype I] [Fintype J] [Fintype C] [Fintype U] [DecidableEq U] in
theorem Next.refl (v : View m I J C U) : v.Next v :=
  ⟨Subset.rfl,Subset.rfl,Subset.rfl,.refl _⟩

omit [Fintype I] [Fintype J] [Fintype C] [Fintype U] [DecidableEq U] in
theorem Next.trans (h : v.Next v') (h' : v'.Next v'') : v.Next v'' :=
  ⟨h.coords.trans h'.coords,h.left.trans h'.left,h.right.trans h'.right,h.zones.trans h'.zones⟩

end View

structure Control (m s : ℕ) (I J C U K : Type) extends View m I J C U where
  left : Cache.Data I (Line m) K s
  right : Cache.Data J (Line m) K s
  front : Matrix I I K
  back : Matrix J J K
  images : C × Bool → Matrix U (Line m) K
  patch : Matrix U U K

namespace Control

abbrev Tape (m s : ℕ) (I J C U : Type) :=
  Both (Both (Cache.Tape I (Line m) s) (Cache.Tape J (Line m) s)) (Measure.Raw C U (Line m))

def chunk (P : Program d m s q c I J C U B) (D : Instance m I J K)
    (i : Fin c) (t : Control m s I J C U K) :=
  t.patch * Chunks.part P.chunks i D.L

def measured (P : Program d m s q c I J C U B) (D : Instance m I J K)
    (i : Fin c) (t : Control m s I J C U K) :=
  Measure.stack t.images (t.chunk P D i)

def tape (P : Program d m s q c I J C U B) (D : Instance m I J K)
    (i : Fin c) (t : Control m s I J C U K) : Tape m s I J C U K :=
  ((t.left.tape,t.right.tape),Dense.lift t.images,t.chunk P D i)

structure Sound (P : Program d m s q c I J C U B) (M : Label m C) (g : Gauge K) (b : ℕ)
    (D : Instance m I J K) (A : C × Bool → Matrix U (Line m) K) (i : Fin c)
    (t : Control m s I J C U K) : Prop where
  left : Residual.Holds g P.kernels.N b D.L t.front t.Y (space D.L t.site.W) t.left
  right : Residual.Holds g P.kernels.N b D.Rᵀ t.back t.Z (space D.Rᵀ t.site.W) t.right
  index : Dense.State A t.images t.F t.site.W
  groups : t.p.Ready P.keys M.tags M.S t.F t.images
  patch : Chart t.patch t.panel (space (Chunks.part P.chunks i D.L) t.site.W)

variable {t t' t'' : Control m s I J C U K} {i i' : Fin c} {j : ℕ} {x : Fin m → K}

theorem Sound.short (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A) :
    Small g (P.low b) (t.measured P D i) :=
  (Measure.short he.buckets ht.index (he.small.1.mono (P.lower_bucket b))
    (he.two.trans (P.lower_bucket b)) ht.patch he.fits.units he.fits.labels).mono
      (Nat.le_add_right _ _)

theorem Sound.independent [DecidableEq I] (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A) :
    Disjoint t.p.active t.W :=
  Measure.active_free he.indexed ht.index ht.groups he.valid.2.2 ht.left.chart

theorem Sound.drop (ht : t.Sound P M g b D A i) (hw : t.site.W.card ≤ P.maximum) :
    (M.S \ t.p.active).card ≤ P.lost :=
  (ht.groups.loss ht.index).trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right P.l hw)))

omit [Fintype U] [DecidableEq U] in
theorem size (hx : Position D M.S t.W x g b j P.batchSize) (hj : j ≤ P.steps) :
    t.site.W.card ≤ P.maximum := by
  rw [View.site]
  simp only [coords_size]
  exact Nat.mul_le_mul_right _ (hx.size.trans (Nat.mul_le_mul_right _ hj))

variable [DecidableEq I]

theorem Sound.transfer (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A) :
    Separate t.p (t.measured P D i) ∧ Disjoint t.p.active t.W ∧
      ∃ E, t.measured P D i = E*(t.front*D.L) :=
  Measure.transfer he.indexed ht.index ht.groups he.valid.2.2 ht.left.chart ht.patch

theorem Sound.capacity [DecidableEq J] (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A)
    {Q : Matrix t.Z t.Y K}
    (hr : (D.atSite t.site t.back x Q).Ready g (P.currentBound b) P.n) :
    Site.Capacity P.kernels P.n P.w t.p (D.epoch t.site t.p t.back)
      (D.atSite t.site t.back x Q) 0 (t.measured P D i) g
      (Fintype.card (Measure.Width C U)) (P.viewBound b) (P.low b) (P.level b) :=
  ⟨hr.raise (P.lower_current b),Instance.survey hr.support Q ht.groups.valid
    (ht.transfer he).1,rfl,ht.short he,Nat.le_add_left _ _,P.lower_view b,
    Nat.le_add_left _ _,Nat.le_add_left _ _,le_rfl,he.fits.width,he.fits.group,he.fits.price⟩

theorem Sound.right_size (ht : t.Sound P M g b D A i) (he : Equipped P M g b z D A)
    (hw : t.site.W.card ≤ P.maximum) :
    P.k*Fintype.card C*2 + t.site.W.card + (t.site.Y.card + P.k*Fintype.card C*2) ≤ P.n := by
  have hy : t.site.Y.card ≤ P.maximum := by
    change t.Y.card ≤ P.maximum
    rw [← ht.left.chart.dim]
    exact ((cols D.L).size _).trans hw
  exact (Nat.add_le_add (Nat.add_le_add_left hw _) (Nat.add_le_add_right hy _)).trans he.fits.room

end Control
end Rank2.Large.Trial
