import Tests.QuotaRun
import Tests.NearGrouped
import GMP.Stable.Price

/-!
# The strict cap after the original-input reduction

All vertices and all pairs survive. Thus the execution on the reduced
input in QuotaRun is the one used in the original-input solver.
-/

namespace GMP.FourStars

open Instance Finset Outer

set_option maxRecDepth 4096
set_option maxHeartbeats 650000

variable {p : Backend}

/-- Sorting the four endpoints of each label never produces a repeated key. -/
theorem retained_all : G.retained = univ := by
  have fit : ∀ i, G.usable i := by decide +kernel
  have inj : ∀ i j, G.key i = G.key j → i = j := by decide +kernel
  apply eq_univ_of_forall
  intro i
  exact (G.mem_retained).mpr ⟨fit i,inj _ _ (G.key_representative i)⟩

theorem active_all : G.active = univ := by
  have cover : ∀ v : Fin 31, ∃ e : Place, (G.edge e).1 = v ∨ (G.edge e).2 = v := by decide +kernel
  apply eq_univ_of_forall
  intro v
  obtain ⟨⟨j,b⟩,h⟩ := cover v
  have kept : j ∈ G.retained := retained_all.symm ▸ mem_univ j
  rcases h with rfl | rfl
  · exact G.active_left kept b
  · exact G.active_right kept b

theorem unchanged : GMP.encode G.pack.reduced = GMP.encode G :=
  NearCapacity.Star.same_encoding G G.pack.reduced (by simp [active_all]) (by simp [retained_all])
    (G.active.orderEmbOfFin rfl) (G.retained.orderEmbOfFin rfl) G.pack.edge

theorem compressed :
    (Reduction.ArrayCode.compress (31,data)).1.2 = (31,data) := by
  have input : GMP.encode G = (31,data) := Endpoints.roundtrip _
  have eq := (Reduction.ArrayCode.compress_spec G).1.graph
  have same := unchanged
  unfold GMP.encode at input same
  rw [same,input] at eq
  exact eq

theorem readout {m : ℕ} {a : Array Bool} (sz : a.size = m) :
    a = GMP.mask (decode m a) := by
  apply Array.ext (sz.trans (size_mask _).symm)
  intro i hi ht
  have h : i < m := sz ▸ hi
  simp [GMP.mask,mem_decode,Array.getElem?_eq_getElem hi]

#print axioms compressed
#print axioms readout

/-- On an input left unchanged by compression the exact wrapper cost
depends on the size of the selected set and the two input dimensions. -/
theorem wrap_price {n m : ℕ} (H : Instance (Fin n) (Fin m)) (q : GMP.Solver)
    (pos : 0 < m) (active : H.active.card = n) (kept : H.retained.card = m)
    (same : GMP.encode H.pack.reduced = GMP.encode H)
    (sz : (q.run (GMP.encode H)).1.size = m) :
    let z := (Reduction.ArrayCode.publicSolver q).run (GMP.encode H)
    z.2 = (131 + 65*n + 633*m + 3*(decode m z.1).card) + (q.run (GMP.encode H)).2 := by
  have size : 0 < H.retained.card →
      (q.run (GMP.encode H.pack.reduced)).1.size = H.retained.card := by
    rw [same,kept]
    exact fun _ => sz
  have f := Reduction.ArrayCode.Exact.public_price H q size
  simp only [GMP.encode] at same ⊢
  rw [Reduction.ArrayCode.reducedTime,same,active,kept,ite_eq_right pos.ne',
    ite_eq_right pos.ne'] at f
  omega

def originalCharge (p : Backend) (I J K : Labels) :=
  15478 + QuotaCost.fee p (GMP.encode G) (board G (stage 0))
    (board G I) (board G J) (board G K) (board G (stage 4))

def OriginalRun (p : Backend) : Prop :=
  ∃ I J K : Labels, CallPath p I J K ∧
    (Capped.solver p).run (31,data) = (GMP.mask (stage 4),originalCharge p I J K)

/-- Starting on the unsimplified graph adds 15478 fixed-record
operations to the exact bill on the six tables and their driver. -/
theorem original (h : GMP.Solves (Capped.solver p)) (run : FullRun p) :
    OriginalRun p := by
  obtain ⟨_,_,ok⟩ := (solves_iff _).mp h
  have win := ok 31 21 G
  have result : ((Capped.solver p).run (GMP.encode G)).1 = GMP.mask (stage 4) := by
    have eq := readout win.1
    rw [unique win.2.1] at eq
    exact eq
  obtain ⟨I,J,K,path,full⟩ := run
  have len : ((Capped.reduced p).run (GMP.encode G)).1.size = 21 := by
    rw [Capped.reduced,Outer.reduced]
    dsimp only
    rw [full,size_mask]
  have price := wrap_price G (Capped.reduced p) (by decide) (by simp [active_all])
    (by simp [retained_all]) unchanged len
  change ((Capped.solver p).run (GMP.encode G)).2 =
    (131 + 65*31 + 633*21 + 3*(decode 21 ((Capped.solver p).run (GMP.encode G)).1).card) +
      (reduceRun (Capped.wrap p) (GMP.encode G)).2 at price
  rw [result,decode_mask,endpoints.2.2.2.1,full] at price
  refine ⟨I,J,K,path,?_⟩
  have eq : GMP.encode G = (31,data) := Endpoints.roundtrip _
  rw [← eq]
  exact Prod.ext result price

#print axioms original

end GMP.FourStars

