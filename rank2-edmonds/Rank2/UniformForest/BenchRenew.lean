import Rank2.UniformForest.BenchConnect
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical


open OnlineRename Link
variable {e : Departure s} {D : Swing e} {H : Draft.Shape e.flight.ledger}


open OnlineSchedule OnlineAssets
namespace Handover
variable {B₀ : Berth m p} {q u : Thin.Choice (Fin p)} {l : Thin.Choice (Line m)}
    {g : Curtain D.Z (Swing.pivot s l)}

open Swing 
universe u₀
variable {ι : Type u₀} {α : Type 1} {V : ι → Wire} {z : α → ι}
    {R : Flow A V} {N : ℕ}


open Space
variable {r : Link A e d n} {w : Code A (Expansion.Columns m p)}
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    {k : Code A (Cup.Pair n D.Z (pivot s l))} {o : Code A g.wire}


open OnlineStrips
variable {F : Guard Rates} {J : Guard (Design m n p)}
set_option maxHeartbeats 860000
set_option maxRecDepth 15000



@[macro_inline] def cache (s : Lane m p) (x : Resident s) : OnlineCache.Source s.e :=
  ⟨x.rows.fin,x.rows.addr,x.rows.listing,x.rows.fee,x.column.value,
    funext x.column.correct⟩

abbrev tuning (m a : ℕ) := 15*(1+a+1)+5*m+2304
abbrev full (m a t : ℕ) := 1+(a+a+a+2*t+4200)+1+exiting m (1+a+1)+1

@[macro_inline] def renew (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m))
    {i : Code A (Supply e q u)} {y : Code A (Extended s.I (Line m) l)}
    (v : Facing D q u l) (b₀ : Baseline r w i c a) (b₁ : EC y c a)
    (h : Blueprint F.spec J.spec c t) (he : s.delay+e.size ≤ J.spec.block)
    (h₀ : Fintype.card s.I ≤ 4*J.spec.block)
    (h₁ : Fintype.card (SpaceIndex s l) ≤ 4*J.spec.block)
    (hi : Function.Injective (pivot s l))
    (hc : tuning t a + 2*levels m ≤ c) (hc' : 4096 ≤ c)
    (hn : fuel m c ≤ N) :
    GF (.keep (D.renew r F.spec J.spec he l h₀ h₁)
      (D.weave (r.pull .fst) F.spec J.spec he (.seq .fst w)
        (.seq .fst i) (.seq .fst y) .snd)) Drafted.view N (full m a t) := by
  let x := OnlineCache.renewEC h v.origin.depth v.width
    v.origin.held v.counted he l h₀ h₁ v.origin.files.known.layout v.arrival.known.layout
    (cache s v.origin) b₀.parcel b₀.files.cache hc'
  have hh : c ≤ N := by unfold fuel at hn;omega
  exact GF.keep (x.mono hh le_rfl)
    (connect (A:=.prod A
      (.prod (.table (Fin n) (.table ↥(Cup.main D.Z (pivot s l)) .field))
        (.table (Line m) (.table ↥(Cup.main D.Z (pivot s l)) .field)))) (F:=F) (J:=J) q u l v (b₀.pull EC.fst) (EC.fst.seq b₁)
      (EC.snd.mono le_rfl (by omega)) h he hi (by unfold tuning at hc;omega) hn)

abbrev budget (m a t : ℕ) :=
  full m a t + 4096*(m+1)+cost (4*width m)+1 + cost (width m)+1+cost (width m)+1

@[macro_inline] def visible (v : Resident s) (F : Guard Rates) (J : Guard (Design m n p))
    (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m)) (h : Blueprint F.spec J.spec c t) :=
  both (decide (v.rows.numbering.size ≤ 4*h.block))
    (both (decide (v.rows.numbering.size + l.1 ≤ 4*h.block))
      (decide (v.cols.numbering.size + q.1 + u.1 ≤ width m)))

theorem visible_iff (v : Resident s) (F : Guard Rates) (J : Guard (Design m n p))
    (q u : Thin.Choice (Fin p)) (l : Thin.Choice (Line m)) (h : Blueprint F.spec J.spec c t) :
    visible v F J q u l h = true ↔ Fintype.card s.I ≤ 4*J.spec.block ∧
      Fintype.card (SpaceIndex s l) ≤ 4*J.spec.block ∧
      Fintype.card (Second e q u) ≤ width m := by
  simp only [visible,both,Bool.and_eq_true,decide_eq_true_iff,size v.rows,size v.cols,
    main_size,side_size,h.hblock]

end Handover
end Rank2.UniformForest.Interior
