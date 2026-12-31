import Rank2.Large.AdvanceControl

/-! Preparation of the moving quotients at the origin. At this
point every covered label has a designated unit in its own two
bucket tables. -/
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

namespace Program
variable (P)
def bucketCost :=
  Fintype.card C * 2 * (5*P.W + 2) +
    Chunks.partWork (Fintype.card U) (Fintype.card (Line m))

def beginCost := 26*(P.kernels.N*P.kernels.N) + 26*(P.kernels.N*P.kernels.N) +
  P.bucketCost + Zones.guideW (Fin m) (Line m) C U 0

def beginPeak (b : ℕ) := max
    (max (Residual.peak P.kernels.N P.kernels.c b) (max (P.bucket b) 2))
    (Zones.guideH P.kernels.N (P.bucket b))

end Program

namespace Control

abbrev Source (m : ℕ) (I J : Type) := Both (Mat I (Line m)) (Mat J (Line m))

def initial (P : Program d m s q c I J C U B) (M : Label m C) (i : Fin c) :
    Code (Source m I J) (Tape m s I J C U) :=
  .pair (.pair (.seq .fst (Cache.init s)) (.seq .snd (Cache.init s)))
    (.seq .fst (.pair (P.full.indexCode P.keys Prod.fst M.pieces)
      (Chunks.partCode P.chunks i)))

def beginAt (P : Program d m s q c I J C U B) (M : Label m C) (i : Fin c) :
    Flow (Source m I J) (Tape m s I J C U) (View m I J C U) :=
  let guide := (Zones.start M.S).guide P.keys M.tags (fun _ => ∅) ∅ ∅
  (((guide.left (Mat U (Line m))).right _).pre (initial P M i)).map
    fun p => ⟨∅,∅,∅,p.2,p.1,∅⟩

omit [DecidableEq C] [Online.Address J] [Online.Address C] in
theorem initial_ok (he : Ready P M g b z D) (i : Fin c) :
    ∃ A l r, Equipped P M g b z D A ∧
      Residual.Holds g P.kernels.N b D.L 1 ∅ ⊥ l ∧
      Residual.Holds g P.kernels.N b D.Rᵀ 1 ∅ ⊥ r ∧
      Meets ((initial P M i).run (height g) (D.L,D.Rᵀ))
        ((l.tape,r.tape),Dense.lift A,Chunks.part P.chunks i D.L)
        (26*(P.kernels.N*P.kernels.N) + 26*(P.kernels.N*P.kernels.N) + P.bucketCost)
        (max (Residual.peak P.kernels.N P.kernels.c b) (max (P.bucket b) 2)) := by
  obtain ⟨l,hl,h₁⟩ := Residual.init_spec he.left
  obtain ⟨r,hr,h₂⟩ := Residual.init_spec he.right
  obtain ⟨A,hA,ha,h₃⟩ := P.full.index_ok P.keys (cell := Prod.fst) he.small.1 he.fits.rows
    he.fits.labels he.fits.units he.valid.1 he.valid.2.1 he.valid.2.2
  have h₄ := Chunks.partCode_ok P.chunks i g D.L
  have hf : Meets ((Code.fst : Code (Source m I J) _).run (height g) (D.L,D.Rᵀ))
      D.L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hs : Meets ((Code.snd : Code (Source m I J) _).run (height g) (D.L,D.Rᵀ))
      D.Rᵀ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨A,l,r,⟨he,hA,ha⟩,hl,hr,?_⟩
  have hv := pair_meets (pair_meets (seq_meets hf h₁) (seq_meets hs h₂))
    (seq_meets hf (pair_meets h₃ h₄))
  simp only [zero_add,zero_max,max_self] at hv
  exact hv


omit [Online.Address J] in
theorem begin_ok (he : Ready P M g b z D) (i : Fin c) :
    ∃ A, ∃ t : Control m s I J C U K, Equipped P M g b z D A ∧ t.W = ∅ ∧
      t.Sound P M g b D A i ∧
      Flow.Holds (beginAt P M i) (height g) (D.L,D.Rᵀ) (t.tape P D i) t.toView
        P.beginCost (P.beginPeak b) := by
  obtain ⟨A,l,r,ha,hl,hr,h₀⟩ := initial_ok he i
  obtain ⟨F,p,Y,_,hp,hY,_,h₁⟩ := Zones.guide_ok
    (Zones.Track.start M.S P.keys M.tags A he.fits.colour) ha.indexed ha.buckets
    (Dense.initial A) he.fits.units he.fits.labels (Subset.rfl)
  let t : Control m s I J C U K := ⟨⟨∅,∅,∅,p,F,∅⟩,l,r,1,1,Y,1⟩
  have hw : t.site.W = ∅ := by simp [t,View.site,coords]
  have hpatch : t.chunk P D i = Chunks.part P.chunks i D.L := Matrix.one_mul _
  refine ⟨A,t,ha,rfl,⟨?_,?_,?_,hp,?_⟩,?_⟩
  · rw [hw]; simpa [space] using hl
  · rw [hw]; simpa [space] using hr
  · rw [hw]; exact hY
  · rw [hw]; simpa [space] using Chart.initial K U
  · rw [tape,hpatch]
    exact (((h₁.left (C := Mat U (Line m)) (Chunks.part P.chunks i D.L)).right
      (C := Both (Cache.Tape I (Line m) s) (Cache.Tape J (Line m) s)) (l.tape,r.tape)).pre h₀).map
      fun p => (⟨∅,∅,∅,p.2,p.1,∅⟩ : View m I J C U)

end Control
end Rank2.Large.Trial
