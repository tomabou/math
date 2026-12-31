import Rank2.UniformForest.Checks
import Rank2.UniformForest.Display

/-! One strip, then a scan of all tests. The logical test family and
its domain are both erased before execution. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Exterior

variable {I : Type} {σ : I ↪ Fin m} {e : I → StripTest m p}
variable {A : Wire} {c : ℕ} {r : Road m} {u : Tags m p}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ} {N : ℕ}

variable [Fintype I] {D : Depot A m (Channel p) Unit}

omit [Fintype I] in
theorem reindex {x : Fin n → Fin m} {y : Fin k → Fin m}
    (h : n = k) (hx : ∀ j, x j = y (Fin.cast h j)) (f : I → Fin 2 → Fin k)
    (P : ∀ l : ℕ, (Fin l → Fin m) → (I → Fin 2 → Fin l) → Type 1) :
    P n x (fun i j => Fin.cast h.symm (f i j)) = P k y f := by
  subst k
  have he : x=y := funext hx
  subst x
  rfl

@[macro_inline] def polls (A : Wire) (hu : Packed σ e u) (hr : r.Fits (StripTest.region e)) :
    FF' (Flow.assured fun i => (e i).code.select
      (StripTest.access (StripTest.east A e) (Component.points (StripTest.region e))
        (StripTest.rowMap e i))) (Jobs.Batch.val (σ:=σ)) 256 (62*m+16) :=
  Eq.mp (reindex hr.card hr.atIndex (StripTest.rowMap e)
    (fun _ x f => FF' (Flow.assured fun i => localJob A (e i) x (f i))
      (Jobs.Batch.val (σ:=σ)) 256 (62*m+16))) (gather A hu (got hr))

@[macro_inline] def recover (d : Display D c b) (hu : Packed σ e u)
    (hc : 256 ≤ c) :
    FF' (StripTest.recover D e) (Jobs.Batch.val (σ:=σ)) c (180*m+b+192) := by
  let t := road u
  have ht := coverage hu
  unfold StripTest.recover Flow.aux
  apply FF'.pad
  apply FF'.charge t (b:=118*m+167) ⟨ht.work,Nat.eq_zero_of_le_zero ht.peak⟩
  apply FF'.keep (d.access ht.val)
  apply ((polls A hu ht.val).mono hc le_rfl).bind (b':=2)
  · intro z
    exact FF'.send (view:=Jobs.Batch.val (σ:=σ)) z EC.fst
  · omega

end Exterior
end Rank2.UniformForest
