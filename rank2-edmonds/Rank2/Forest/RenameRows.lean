import Rank2.Forest.Dues

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
noncomputable section
namespace Rank2.Forest.Epoch.Rename
open Internal Space Meso Meso.Delay Code Run Circuit Transfer
open scoped Classical

variable {m n p c u h d : ℕ} {K I J H : Type} [Field K]
    {f : Rates} {j : Design m n p} {s : Lane m p}
    {A B : Wire} {g : Gauge K}
    {Y : Memory m p} {E : Support m} {e : I → Line m}
    {x : A K} {z : Fin d → K} {a : Fin m → K} {v : Probe p K}
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {l : Spool s n K}


variable [Fintype I] [Fintype J] {U : Matrix I H K}

omit [Fintype I] in
/-- Reordering a basis leaves the spanned subspace unchanged. -/
theorem spans (q : J ≃ I) (U : Matrix I H K) : Spans (U.submatrix q id) U := by
  have hp := (Spans.refl (U.submatrix q id)).rows q.symm
  simpa only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Function.id_comp,
    Matrix.submatrix_id_id] using hp

omit [Fintype I] [Fintype J] in
theorem reduced [DecidableEq I] [DecidableEq J] (q : J ≃ I) {b : I → H}
    (hr : Reduced b U) : Reduced (b ∘ q) (U.submatrix q id) := by
  change (U.submatrix id b).submatrix q q = _
  rw [show U.submatrix id b = 1 from hr,Matrix.submatrix_one_equiv]

theorem source (q : J ≃ I) (hs : Source g h U) : Source g h (U.submatrix q id) := by
  obtain ⟨X,hx,hq⟩ := hs
  exact ⟨X.submatrix q id,hx.submatrix q id,((spans q X).trans hq).rows q⟩

variable {O : Memory m p} {t : Tracks O Y} {M : Matrix I (Line m) K} {b : Right m K}
    {P : Matrix I (Fin p) K} {R₀ : EntryTable m p K} {T : Finset O.nodes}

theorem space (q : J ≃ I) {D : Mid m K} (hs : MainSpace t D C b L M) :
    MainSpace t D C b L (M.submatrix q id) := by
  have hu := spans q M
  exact ⟨hu.trans hs.first,hu.trans hs.core,
    fun i hi he j => hu.trans (hs.stock.fresh i hi he j),
    fun i hi j => hu.trans (hs.stock.tall i hi j),
    fun i hi => hu.trans (hs.stock.saved i hi)⟩

theorem terminals (q : J ≃ I) (hs : Terminals O T R₀ R P) :
    Terminals O T R₀ R (P.submatrix q id) :=
  ⟨(spans q P).trans hs.change,fun i hi => (spans q P).trans (hs.saved i hi)⟩

end Rank2.Forest.Epoch.Rename

