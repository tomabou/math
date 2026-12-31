import Rank2.UniformForest.BenchExport
import Rank2.OnlineFeed.Filled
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
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000
namespace Main

section

variable {I J : Type} [fi : Fintype I] [Fintype J] [ki : Address I] [Address J]
    [DecidableEq I] [DecidableEq J]
    {z₀ : Code A (Mat I (Line m))} {w₀ : Bank A J (Line m)} {f₀ : I → Line m}

@[macro_inline] def feed
    (z : Blueprint f j c t) (F : Fintype I)
    (g : Address I) (hg : g = ki)
    (L : @Listing I g) (hl : @Listing.fee I g L ≤ 32)
    (h : I → Line m) (hi : h=f₀)
    (w : EC z₀ c a) (t₀ : Budget.Source w₀ c 2)
    (hc : 65536+a ≤ c) :
    FF (@Rates.fill _ _ _ f j A I (Line m) J fi _ _ _ _ _ ki _ _ f₀ (@Code.get I (Line m) A fi _ z₀) w₀)
      c 32768 := by
  subst f₀
  letI := ki
  refine Eq.mp (congrArg (fun ft : Fintype I =>
    letI := ft
    FF (f.fill j h (Code.get z₀) w₀) c 32768)
    (Subsingleton.elim F fi)) ?_
  letI := F
  refine Eq.mp (congrArg (fun g₀ : Address I =>
    letI := g₀
    FF (f.fill j h (Code.get z₀) w₀) c 32768) hg) ?_
  letI := g
  letI := L
  exact OnlineFeed.fillFF (y:=Code.get z₀) (z₀:=w₀) z.feedKit z.hfeedKit z.chips z.hx h
    (fun i j => (w.atIdx i (by omega)).atIdx j (by omega))
    t₀.size t₀.card t₀.cell hl (by change 3 ≤ 32; decide) (by omega) (by omega)

end
open Contribution
variable {K₀ : ℕ}
@[macro_inline] def assembleGuard (prior : Budget.Origin s) (v : Layout s.Y) (x : Layout D.Z)
    (b : Budget.TransferSet D) {z : Code A (Mat (Line m) (Line m))}
    {y : Code A (Swing.Duo m)} (q : Guard (Code A (Mat (Line K₀) (Line m))))
    (size : ℕ) (hs : size = K₀)
    (hz : EC z c a) (hy : EC y c 1) (hq : EC q.spec c t) (hc : a+t+9 ≤ c) :
    Budget.Source (Contribution.read (Z:=D.Z) s.tracks D.home e.flight.changes
      (Code.get z) (.seq y .fst) (.seq y .snd) (Code.get q.spec)) c 2 := by
  subst K₀
  exact Budget.assemble prior v x b hz hy hq (by omega)

@[macro_inline] def assemble (prior : Budget.Origin s) (v : Layout s.Y) (x : Layout D.Z)
    (b : Budget.TransferSet D) {z : Code A (Mat (Line m) (Line m))}
    {y : Code A (Swing.Duo m)} {q : Code A (Mat (Line K₀) (Line m))}
    (size : ℕ) (hs : size = K₀)
    (hz : EC z c a) (hy : EC y c 1) (hq : EC q c t) (hc : a+t+9 ≤ c) :
    Budget.Source (Contribution.read (Z:=D.Z) s.tracks D.home e.flight.changes
      (Code.get z) (.seq y .fst) (.seq y .snd) (Code.get q)) c 2 :=
  Guard.call (P:=fun u : Code A (Mat (Line K₀) (Line m)) =>
    ∀ size : ℕ, size = K₀ → EC z c a → EC y c 1 → EC u c t → a+t+9 ≤ c →
    Budget.Source (Contribution.read (Z:=D.Z) s.tracks D.home e.flight.changes
      (Code.get z) (.seq y .fst) (.seq y .snd) (Code.get u)) c 2)
    (assembleGuard prior v x b) q size hs hz hy hq hc

variable {r : Link A e d n} {z₀ : Code A (Duo m)}

@[macro_inline] def augmented (v : Resident s) (x : Locked D.berth)
    (b : Budget.TransferSet D) (size : ℕ) (hs : size = e.size)
    (old : Inspect.Files r.old c a) (parcel : EC r.parcel c a)
    (y₁ : EC z₀ c 1)
    (plan : Blueprint f j c t) (hc : 65536+2*a ≤ c) :
    FF ((RowDirectory.required D).extend r f j z₀) c 32768 := by
  rw [RowDirectory.extend_required]
  let x₀ := assemble v.origin v.files.known.layout x.known.layout b size hs old.old y₁
    (q:=Swing.wMap r)
    (((((parcel.seq EC.snd).seq EC.fst).seq EC.snd).seq EC.snd).seq EC.fst)
    (by omega)
  exact feed (ki:=s.keyI) plan v.rows.fin v.rows.addr v.rows.correct v.rows.listing v.rows.fee
    v.column.value (funext v.column.correct) old.main x₀ (by omega)

end Main

end Handover
end Rank2.UniformForest.Interior
