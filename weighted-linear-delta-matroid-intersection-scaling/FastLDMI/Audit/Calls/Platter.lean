import FastLDMI.Audit.Calls.Receipt
import FastLDMI.Global.Concrete.Search

/-! # The root search and its erased program -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Audit.Calls
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small Pulse Redo Platter
noncomputable section
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 450000


section SmallDesk
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L A : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {H D : Finset V}
    {Y Y₀ W : Badge.Info V K} {z : V → Spoke.Cell V K}
    {N M R γ b c t n f g w a₀ : ℕ} {ε : ℝ} {useTies : Bool}
    {p : MM.Bank} {q : Arithmetic ε} {r : V ≃ Fin n}
    {e : Fin b → V} {idx : V → Fin b} {v : Axis V} {l : List V}
variable {d : Plan ε V K} {π : V ≃ Fin d.axis.len}
    {s : Scene d M γ f t c g w P X L Y₀ z}


theorem issue_link (u : Piece d X g h e idx)
    (s : Scene d M γ f t c g w P X L Y₀ z) (p : P.mate h ≠ h) :
    Linked (d.desk.process b) (P.mate,h,idx h,X.nodes h,e) 30 pass
      (Platter.issue d P.mate X e idx h) := by
  have a := s.localSolver u.small.1 b u.small.below u.fits
  obtain ⟨w,⟨c,run,_⟩,_⟩ :=
    a.run s.alt s.honest (s.stored u.fixed) u.layout u.head (s.paired p)
  refine Linked.before (p:=d.desk.process b) (x:=(P.mate,h,idx h,X.nodes h,e))
    (d.desk.det b) ⟨∅,fun _ => 0,0,fun _ => ∅⟩ ⟨w,c,run⟩ rfl ?_
  simp only [Platter.issue,bind_time,Pulse.read,ref_time,ref_val,Pulse.join]
  omega

theorem issue_concrete (u : Piece d X g h e idx)
    (s : Scene d M γ f t c g w P X L Y₀ z) (p : P.mate h ≠ h) :
    Linked (d.desk.process b) (P.mate,h,idx h,X.nodes h,e) 30 pass
      (Platter.Concrete.issue (Platter.Concrete.erase d) P.mate X e idx h) :=
  issue_link u s p

end SmallDesk

section RootSearch
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {F : Chart T I K} {X : Store (Axes T I) K}
    {L A : Square T I K} {x : Bed (Axes T I) K} {H D : Finset (Axes T I)}
    {Y Y₀ : Badge.Info (Axes T I) K} {z : Axes T I → Spoke.Cell (Axes T I) K}
    {N M R γ b c t n f g w a₀ m : ℕ} {ε C : ℝ}
    {d : Plan ε (Axes T I) K} {q : Cap} {h : Compressed.Catalog}
    {s : Surface (plant F) All x L}
    {tt : Axis T} {ii : Axis I} {ll : Axis (Axes T I)}

open Blocking.Tree

variable {v : Shelf s.ports K} {j : Finset T} {l : ℕ}

theorem query_link (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (b : Query.Selected (wire v) F.live g j D l)
    (r : Task.Under (h.task tt ll n v.slots H) (wire v,F.live,g) (j,D)
      (budget (fee C ε n) n m w (Shelf.charged v.slots.track v.slots.hub H D).card))
    {z₀ : Cache (Axes T I)}
    (y : (procedure (extract ll)).Under (z₀,v.ranking.toTrack.top D) (resolvedAxes v D) (outlay ll γ)) :
    Linked (routine (K:=K) tt ii ll h n v.slots H)
      (v.slots,dense v,z₀,F.live,g) 38 pass
      (Platter.query (K:=K) tt ii ll u n (H,v.slots,dense v,z₀) F.live g) := by
  obtain ⟨t,z,_⟩ := Batch.execute tt ii ll _ _ b r y
  refine Linked.before (p:=routine (K:=K) tt ii ll h n v.slots H)
    (x:=(v.slots,dense v,z₀,F.live,g))
    (Platter.routine_det (K:=K) tt ii ll u n v.slots H) (∅,∅,0)
    ⟨(j,resolved v D,l),t,z⟩ rfl ?_
  simp only [Platter.query,bind_time,Pulse.fst,Pulse.snd,Pulse.join]
  omega

theorem query_concrete (u : Compressed.Uniform h C ε) (tt : Axis T) (ii : Axis I) (ll : Axis (Axes T I))
    (b : Query.Selected (wire v) F.live g j D l)
    (r : Task.Under (h.task tt ll n v.slots H) (wire v,F.live,g) (j,D)
      (budget (fee C ε n) n m w (Shelf.charged v.slots.track v.slots.hub H D).card))
    {z₀ : Cache (Axes T I)}
    (y : (procedure (extract ll)).Under (z₀,v.ranking.toTrack.top D) (resolvedAxes v D) (outlay ll γ)) :
    Linked (routine (K:=K) tt ii ll h n v.slots H)
      (v.slots,dense v,z₀,F.live,g) 38 pass
      (Platter.Concrete.query (K:=K) tt ii ll (Platter.Concrete.functional u)
        n (H,v.slots,dense v,z₀) F.live g) :=
  query_link u tt ii ll b r y

end RootSearch

end
end FastLDMI.Audit.Calls
