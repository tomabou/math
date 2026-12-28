import GMP.Near.Stage.Build

/-! # Compatibility of the actual deck with an orientation's next epoch -/

namespace GMP.Near.Stage

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed
open GMP.Reduction.ArrayCode (keep)
open GMP.Panels.FrozenChart
open GMP.Shell
open GMP.Plugs (Record)

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels GMP.Panels.Commit GMP.Shell.Meta
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset

variable {n m k d i : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {L : Trail.Library} {S : Plugs.Store}
  {r : FrozenChart.Row n m} {f : Bool} {F : Array Tree.Row}
  {u : Near.Contact.Base} {c : Cluster.Store} {P : Tour.Points} {g : Near.Source 4}
  {A : Near.Aggregate.Axes} {l : Near.Contact.Labels}

attribute [local irreducible] FrozenChart.pack


open GMP.Near.Atlas (menu deck)
open GMP.Panels.FrozenChart.EntryList (Primed)
variable {Y : Type} {project : Y → Stage.Map} {q : Atlas.Store}
    {Q : Bins.Snapshot (Replay.State Y)} {w : ℕ}

def region (f : Bool) (project : Y → Stage.Map) (z : Y × ℕ) := route f (project z.1,z.2)

def regionCode (f : Bool) (p : View GMP.Panels.Bit project) : Formula GMP.Panels.Bit (region f project) :=
  Formula.focus (h := fun z : Y × ℕ => (project z.1,z.2))
    (.pair (.comp (.fst .arg) p) (.snd .arg)) (routeCode f)

def Present (h : FrozenChart G s t k a) (project : Y → Stage.Map)
    (q : Atlas.Store) (Q : Bins.Snapshot (Replay.State Y)) :=
  ∀ z, Q.valid z → z.1 = q.1 ∧ project z.2 = (k,h.pack.1.1)

theorem installed (v : Valid f h F u c P S g A) (showing : Present h project q Q) :
    Replay.Installed g (deck k q) (region f project) Q := by
  intro z ok i hi
  obtain ⟨store,map⟩ := showing z ok
  let r : FrozenChart.Row n m := ⟨i,hi.trans_eq v.size⟩
  have e : (Near.row g i).1 = tag f ((k,h.pack.1.1),i) := v.region r
  rw [store,region,map,route_eq,Replay.seen,e,deck]

def ports (f : Bool) (p : View GMP.Panels.Bit project) (a : Bins.Access (Replay.State Y))
    (r : Filter.Pack (Replay.State Y)) :=
  Atlas.ports a r (regionCode f p)

theorem first (g : Near.Source 4) (V U : Short.Menu) (zero : V.width = 0) :
    Pure.Advances g V U := by
  simp [Pure.Advances,zero]

def Admits (f : Bool) (p : View GMP.Panels.Bit project) (C : ℕ) :=
  ∀ {n m k w : ℕ} {G : Instance (Fin n) (Fin m)}
    {s : UMP.Selection m} {t : UMP.HI.State (Node n m) GMP.Panels.Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u : Near.Contact.Base} {c : Cluster.Store}
    {F : Array Tree.Row} {P : Tour.Points} {S : Plugs.Store} {M : Markers.Table}
    {out : Axis.Tape} {x : Engine.Batch 4} {q : Atlas.Store}
    {Q : Bins.Snapshot (Replay.State Y)} {V : Short.Menu}
    {reader : Bins.Access (Replay.State Y)} {filter : Filter.Pack (Replay.State Y)}
    {vals : Pure.Values},
    Valid f h F u c P S x.s x.r → Primed h M P out w q → Present h project q Q →
    Pure.Advances x.s V (menu k x.s w q) → 96*w ≤ x.cuts → w+1 ≤ x.b →
    (x.tiny = false → Pure.Coordinates x.s x.r filter Q vals x.extra) →
    ∃ B A, Engine.Phase x (ports f p reader filter) C Q V (menu k x.s w q) vals B A

theorem phases (f : Bool) (p : View GMP.Panels.Bit project) :
    ∃ K : ℕ, ∀ C ≥ K, Admits f p C := by
  obtain ⟨B,read⟩ := Replay.reads (regionCode f p)
  obtain ⟨T,test⟩ := Replay.tests (regionCode f p)
  refine ⟨B+T+1+2*(28*1+2)^13,?_⟩
  intro C hc n m k w G s t a h u c F P S M out x q Q V reader filter vals
    valid primed present next cuts small coord
  have i := installed valid present
  have reg := primed.registered x.s
  refine ⟨B,T*(w+1),read i w,test reg i,reg.compatible x.r,next,cuts,?_,?_,?_,coord⟩
  · have lim : w ≤ 1*x.b := by omega
    exact (Replay.copies_le lim x.pos).trans (Nat.mul_le_mul_right _ (by omega))
  · exact (show B ≤ C by omega).trans (Nat.le_mul_of_pos_right _ x.pos)
  calc
    T*(w+1)+1 ≤ T*x.b+x.b := Nat.add_le_add (Nat.mul_le_mul_left _ small) x.pos
    _ = (T+1)*x.b := (Nat.succ_mul ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end GMP.Near.Stage
