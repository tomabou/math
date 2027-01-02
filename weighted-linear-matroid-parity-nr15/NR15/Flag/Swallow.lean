import NR15.Flag.FlockSpare
import NR15.Flag.WarmPath
import NR15.Flag.WarmProbes
import NR15.Flag.VesselPublish
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l h o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ} {v : Fin N → F} {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

/-- Immutable data of a pass. Values with no numerical representation
are only used in the proof, never in the paid input or state. -/
structure Scene (F : Type) [Field F] [DecidableEq F] (N m : ℕ) (x : Cabinet F) where
  δ : ℝ
  C : Relay.Solver F
  a : Fold.Panel F
  U : Type
  job : Reprice.Task U N
  f : Fin m → U
  A : Matrix (Fin N) (Fin N) F
  r : Profile a x job f
  pay : Fin m → ℤ
  s : Fin N → ℤ
  V : Publication F N (Fin m)
  ξ : Mem ℕ
  σ : Mem ℕ
  τ : Mem ℕ
  code : Epoch.Codes
  stamp : Slot x → ℕ
  pick : Slot x → Fin N
  E : Pullback F N
  Ψ : ℕ → Dual F (Fin N → F)
  alt : Alt A
  R : ℕ
  h : ℕ
  S : ℕ
  L : ℕ
  J : ℕ
  l : ℕ
  moment : ℕ
  clock : ℕ
  env : Atlas δ C A r pay s V ξ σ τ code stamp pick E Ψ alt R h S L J l clock
  fit : Flock.Fits r.sound s code.1 R J S

variable {e : Scene F N m x}

namespace Scene
variable (e)
def K := e.code.1
def p := e.r.sound
def uid := fun i : Fin N => e.ξ i.val
def form := Wedge.Form.val (matrixForm e.alt)
def len (q : Slot x) := Ridge.finish e.p q
def center (q : Slot x) := slotAt e.p q 0
def cutoff (q : Slot x) := Ridge.cutoff e.K e.p e.moment q
def last (q : Slot x) := Ridge.terminal e.K e.p e.moment q
def room (q : Slot x) := Flock.ticket e.p q
def agenda (z : Mem Card) : Sail.Agenda F :=
  ((Ridge.index x,e.σ,e.τ,e.code),e.a,z,e.ξ,Level.count x)
def command (z : Mem Card) (q : Slot x) :=
  head (e.agenda z,Sail.plan (Ridge.index x,q.val)) (lists x e.a) (e.S*e.h) e.l
def side (q : Slot x) (z : Mem Card) (Q : Mix.Reg F N) (Y : Fin N → Fin N → F) :=
  Sail.peers e.p q e.s e.E e.ξ Q Y (e.agenda z) e.pick
theorem first (q : Slot x) : Beat e.p q (e.center q) false 0 := origin _ _
theorem keys : Flock.Base e.p e.ξ e.code e.stamp :=
  ⟨e.fit.dim,⟨_,e.env.age⟩,e.env.keys,e.env.bound,e.env.inj⟩
theorem nonempty (q : Slot x) : 0 < e.len q := positive _ _
end Scene

structure Launch (e : Scene F N m x) (q : Slot x) where
  Y : Fin N → Fin N → F
  Q : Mix.Reg F N
  z : Mem Card
  Z : TagTree.Array
  L : Grid F
  seed : Chamber.Cell F N m
  ready : Supply e.a e.p q e.V e.s e.E e.Ψ e.ξ Y (Q ⊔ fieldRows e.s e.ξ Y)
    Q e.code e.stamp z Z (e.cutoff q) L
  skiff : Skiff e.a e.p (e.center q) e.s e.V e.E e.code e.stamp e.pick z Z Y Q seed

namespace Launch
variable (u : Launch e q)
def crew := e.side q u.z u.Q u.Y
def panel := e.command u.z q
def mark := Splice.mark (Sail.sailing e.a u.z
  (Sail.heading e.code e.p e.stamp e.pick (e.center q)) (e.center q))
def audience := Splice.audience (Fold.book x,(e.center q).val)
def tests := Mix.Relabel.tests (audience (q:=q) (e:=e)) (Mix.armShelf u.seed.packet) u.mark u.L
def init : State F :=
  (u.panel,live u.z u.Z u.tests u.seed,startup F u.seed.packet)
theorem owns : Crossing.support u.seed.packet false ⊆ keepers e.K e.p e.stamp q :=
  skiff_owned (e.first q) u.skiff
end Launch

structure Receipt (e : Scene F N m x) (q : Slot x) where
  u : Launch e q
  T : Mem (Station.Node F N)
  D : Mem (Station.Stroke F N)
  X : Mem (Chamber.Cell F N m)
  H : Mem Card
  B : TagTree.Array
  L : Grid F
  w : Cassette.Record F
  done : Position e.C e.A e.r e.pay e.s e.V e.ξ e.code e.stamp e.pick e.E e.Ψ q
    u.crew (e.cutoff q) u.z u.Z u.tests u.seed e.J e.l (e.len q) T D X H B L w

def cabinet (T : Mem (Station.Node F N)) (t : ℕ) :=
  Mix.cabinet (Station.Node.list ∘ T) (Station.Node.arms ∘ T) t
def packet (T : Mem (Station.Node F N)) (t : ℕ) :=
  Mix.Pack.shelf (t,Station.Node.list ∘ T)
def rowsAt (T : Mem (Station.Node F N)) (t : ℕ) := (T t).chart.atRow

namespace Receipt
variable (a : Receipt e q)
def out := a.X (e.len q)
def state : State F := (a.u.panel,live a.H a.B a.L a.out,a.w)
def card := a.H q.val
def arms := cabinet a.T (e.len q)
def Y := rowsAt a.T (e.len q)
def plan (t : ℕ) : Signal.Plan F :=
  (a.state,t,Signal.seen (t,Sail.plan (Ridge.index x,q.val),a.w.2))
theorem finished : Coffer e.p e.K e.stamp e.s e.ξ e.E e.V e.Ψ q (late q)
    a.out (a.D (e.len q-1)) a.B a.L := (Vessel.terminal a.done).1
theorem landed : Landed x e.V e.s (Fold.top q) (Fold.hub e.p q) a.card
    a.B (Zone.endAt e.K (address e.K e.p e.stamp q)) (Bottom.limit e.p q) a.out :=
  report e.env a.done

theorem names {i} (h : i ≤ e.len q) :
    Crossing.support (a.T i).list false ⊆ keepers e.K e.p e.stamp q := by
  rw [a.done.past i h]
  change Crossing.support (a.X i).packet false ⊆ _
  cases i with
  | zero => rw [a.done.seed]; exact a.u.owns
  | succ i =>
    obtain ⟨r,d,b⟩ := exists_beat (show i < Ridge.finish e.p q from h)
    obtain ⟨_,_,_,w,_⟩ := a.done.log.saved i h _ _ b
    obtain ⟨_,g⟩ := w.result
    exact fun _ k => keepers_mono b.sub (g.names k)

theorem framed {b : Mix.Shelf} (h : t ≤ e.len q) (g : Mix.Same b (packet a.T t)) :
    Flock.Framed e.p e.K e.J e.stamp q (cabinet a.T t) b := by
  have y := a.done.course.stored (e.nonempty q)
  refine ⟨⟨Mix.cabinet_consistent y.sequence.stay (y.sequence.flags true)
    (y.sequence.flags false) h,?_⟩,g.records Mix.Pack.recorded,?_⟩
  · rintro c j v ⟨u,_⟩
    obtain ⟨i,k,w⟩ := Weave.mem_saved.mp u
    exact a.names (k.trans h) (Mix.all_wanted w)
  intro c
  rw [g.size c Mix.classify_orderly]
  exact (Mix.cabinet_size (y.sequence.flags c) h).trans
    (y.limits.atStart (d:=Ramp.query a.w.1.1 a.w.1.2.1 0 (e.len q) 0 false e.l) h)

theorem full : Flock.Framed e.p e.K e.J e.stamp q a.arms a.w.1.2.2 :=
  a.framed le_rfl (a.done.course.stored (e.nonempty q)).same

theorem pass (u : t < e.len q) :
    Signal.Passage e.δ e.p q e.K e.R e.h e.S e.L e.J e.l e.s e.uid a.T a.D a.u.crew (a.plan t) :=
  e.env.passage a.u.ready a.done u
theorem external : Signal.Guests (e.len q) e.s e.uid a.T a.D a.u.crew a.u.Q :=
  e.env.guests a.u.ready a.done

end Receipt
end NR15.Flag.Aux.Vessel.Win
