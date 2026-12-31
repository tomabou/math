import Rank2.OnlineThin.Union
import Rank2.Online.Initial
import Rank2.OnlineThin.Flags
import Rank2.OnlineMatrix.Gauss

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


variable [Fintype I] [Fintype J] [Address I] [Address J] [DecidableEq J]
    {h : ℕ} [Field K] [DecidableEq K] {g : Gauge K} {M : Matrix I J K}
    {S U : Finset J} {q : Pool I J} {r : ℕ} {v : ℕ}
    {R : (Answer I J) K → Prop}

noncomputable def pool (C : UniformMM.Config) (n : ℕ) (I J : Type)
    [Address I] [Address J] [Fintype I] : Pool I J :=
  fun s => Online.Ordinal.inverse C (2*n) I s

noncomputable def reduce (q : Pool I J) (S U : Finset J) (k : Finset J → Solve I J) :
    Solve I J :=
  reserve (unionBill S U)
    (.keep (panel (Code.get .arg) q (S ∪ U)) (mark (S ∪ U) k))

def reduceW (n w : ℕ) := 160*(n*n)+w

omit [Fintype I] [Fintype J] [Address I] [Address J] in
theorem single_work (i : ℕ) (hn : 0 < n) (hi : i ≤ n)
    (hs : S.card ≤ n) (hu : U.card ≤ n) :
    3*unionBill S U + (panelW n w +
      (3*((S ∪ U).card+1) + ((S ∪ U).card*(i*9+1+1)+v))) ≤ reduceW n w + v := by
  have he : (S ∪ U).card ≤ 2*n := (Finset.card_union_le ..).trans (by omega)
  have ht := Nat.mul_le_mul he (show i*9+1+1 ≤ n*9+1+1 by omega)
  have hx : (S.card+U.card+1)^2 ≤ (2*n+1)^2 := Nat.pow_le_pow_left (by omega) _
  unfold unionBill panelW reduceW
  nlinarith

theorem reduce_runs {k : Finset J → Solve I J}
    (hm : Small g h M) (hq : Solves q n w H) (hn : 0 < n)
    (hi : Fintype.card I ≤ n) (hs : S.card ≤ n) (hu : U.card ≤ n)
    (hk : ∀ E, E.card ≤ n → Covers M E (S ∪ U) → Runs g (k E) M R v b) :
    Runs g (reduce q S U k) M R (reduceW n w + v) (max (panelH n h H) b) := by
  have he : (S ∪ U).card ≤ 2*n := (Finset.card_union_le ..).trans (by omega)
  have hr : Reads g Code.arg M M 0 h := ⟨rfl,le_rfl,Nat.zero_le _⟩
  obtain ⟨r,P,hp,hv⟩ := panel_meets (Delivers.read hr hm) hq hn hi he
  obtain ⟨hsize,hc⟩ := select_valid hv (actual_pattern P)
  obtain ⟨z,hz,ht⟩ := hk _ (hsize.trans hi) hc
  exact ⟨z,(reserve_ok (unionBill S U) (keep_meets hp
    (mark_ok (r:=r) (q:=k) hz))).weaken (single_work _ hn hi hs hu) le_rfl,ht⟩

variable [Listing I] [Listing J]
@[noinline, nospecialize] def panelEC (C : UniformMM.Config) (n : ℕ) (S : Finset J)
    (hi : Listing.fee I ≤ 64) :
    EC (panel (Code.get .arg) (pool C n I J) S) basisCost 128 := by
  have e : EC (pool C n I J S) basisCost 0 :=
    Online.Ordinal.gauss C (2*n) (by rw [Auto.feeSet]; unfold basisCost;omega)
  unfold panel basisCost
  emit_ec [e]

@[macro_inline] def reduceEC (C : UniformMM.Config) (n : ℕ) (S U : Finset J)
    {k : Finset J → Solve I J} (e : ∀ t, EC (k t) basisCost 1024)
    (hi : Listing.fee I ≤ 64) :
    EC (reduce (pool C n I J) S U k) basisCost 0 := by
  obtain ⟨hv,hw,hp⟩ := merge_ok S U
  -- Also prepare the subtype indexing the merged columns.
  have hl : S.card + U.card ≤ unionBill S U := by unfold unionBill;nlinarith
  have hb := (Nat.add_le_add_right hw (indexCost (S.card + U.card))).trans
    (list_extra hl)
  refine fund (a:=129)
    (fun _ => Online.tick (merge S U) (indexCost (S.card+U.card))) hv hb hp
    (by show 0 < unionBill S U; unfold unionBill;positivity) ?_ (by decide)
  intro t ht
  rw [← ht]
  exact ((panelEC C n t hi).keep (markEC t e hi)).up (by decide)

end Rank2.OnlineThin

