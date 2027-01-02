import NR15.Flag.SwallowEmits
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}


/-- A numerical accumulation of one forward pass, with a separate
execution record indexed by the original root of each retained path. -/
abbrev Dossier (F : Type) := Mem Card × TagTree.Array × Grid F × Mem (State F)
def file (v : Dossier F) (i : ℕ) (a : State F) : Dossier F :=
  (store v.1 i (a.2.1.1 i),a.2.1.2.1,News.copy (i,a,v.2.2.1),store v.2.2.2 i a)

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
namespace Scene
variable (e)
def level := Zone.base e.K e.moment 0
def stop (q : Slot x) := Zone.endAt e.K (address e.K e.p e.stamp q)
theorem level_le (q : Slot x) : e.level ≤ e.cutoff q :=
  mono_mark (Nat.le_add_right ..)
theorem enough : m ≤ e.level :=
  e.env.high.trans ((show e.K ≤ Zone.span e.K by unfold Zone.span;omega).trans (Zone.lower _ _ _))
theorem sent (h : e.room q < e.room r) : e.last q ≤ e.cutoff r :=
  ordered_marks (Flock.first h)
end Scene

structure Published (d₀ : Contour e) (v₀ : Dossier F) (a : Receipt e q) : Prop
    extends Ready d₀ a.u where
  arms : d₀.A q = a.arms
  entire : d₀.Y q = a.Y
  state : v₀.2.2.2 q.val = a.state
  card : v₀.1 q.val = a.card
  earlier : ∀ r, Ridge.root e.p r → e.room r < e.room q → v₀.1 r.val = a.u.z r.val
  clock : e.stop q ≤ e.last q
  letters : TagTree.Agrees a.B v₀.2.1 (e.stop q)
  trial : ∀ j v, cargo e.E a.out false j v → Torch.Emits e.p e.Ψ q (late q) v₀.2.2.1 j v

structure Issuing (v₀ : Dossier F) (a : Receipt e q) : Prop where
  cards : a.u.z = v₀.1
  tags : a.u.Z = v₀.2.1
  grid : a.u.L = v₀.2.2.1

namespace Issuing
variable (h : Issuing v₀ a)
include h
theorem grid_eq : (file v₀ q.val a.state).2.2.1 = a.newGrid := by
  change News.copy (q.val,a.state,v₀.2.2.1) = _
  rw [← h.grid];rfl
theorem agrees : TagTree.Agrees v₀.2.1 (file v₀ q.val a.state).2.1 (e.cutoff q) := by
  rw [← h.tags]
  exact a.done.former
theorem published (ok : Match (d₀.save a) a) (z : e.stop q ≤ e.last q) :
    Published (d₀.save a) (file v₀ q.val a.state) a := by
  refine ⟨ok.toReady,ok.after,ok.full,store_same ..,store_same ..,?_,z,fun _ _ => rfl,?_⟩
  · intro r _ v
    rw [h.cards]
    exact store_other _ _ (Fin.val_ne_of_ne (show r ≠ q from fun l => v.ne (congrArg _ l)))
  rw [h.grid_eq]
  exact fun _ _ u => a.emits_arm u
end Issuing

namespace Published
variable (w : Published d₀ v₀ a)
include w
theorem ledger : Landed x e.V e.s (Fold.top q) (Fold.hub e.p q) (v₀.1 q.val)
    v₀.2.1 (e.stop q) (Bottom.limit e.p q) a.out := by
  rw [w.card];exact a.landed.grow w.letters le_rfl
theorem ownership : Crossing.support (v₀.1 q.val).1 false ⊆ keepers e.K e.p e.stamp q := by
  rw [w.card,a.packet_eq]
  exact a.finished.names

theorem prior {b : Receipt e r} (y : Issuing v₀ b) (ok : root e.p r)
    (l : e.room q < e.room r) : Published (d₀.save b) (file v₀ r.val b.state) a := by
  have g : q ≠ r := fun t => l.ne (congrArg _ t)
  have t := Fin.val_ne_of_ne g
  refine ⟨w.toReady.saved b l.le,?_,?_,?_,?_,?_,w.clock,?_,?_⟩
  · simpa only [Contour.save,Function.update_of_ne g] using w.arms
  · simpa only [Contour.save,Function.update_of_ne g] using w.entire
  · exact (store_other _ _ t).trans w.state
  · exact (store_other _ _ t).trans w.card
  · intro s u m
    have h : s ≠ r := fun k => (m.trans l).ne (congrArg _ k)
    exact (store_other _ _ (Fin.val_ne_of_ne h)).trans (w.earlier s u m)
  · exact fun i h => (y.agrees _ (h.trans_le (w.clock.trans (e.sent l)))).trans (w.letters i h)
  rw [y.grid_eq]
  intro j v z c d m
  rw [b.other_arm ok w.root g (a.finished.names z.1),y.grid]
  exact w.trial j v z c d m
end Published

end NR15.Flag.Aux.Vessel.Win

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace NR15.Flag.Aux.Vessel.Win
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover NR53.Branched.Rescan.Period
open NR53.Skew.Hubs NR53.Wedge
open Station.Menu Ridge
open Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N m n t i j k l o L S R : ℕ}
    {x : Cabinet F} 
    {q q₀ q₁ z r : Slot x}
    {s : Fin N → ℤ}  {c d : Bool}
    {δ : ℝ} {C : Relay.Solver F}

variable {e : Scene F N m x} {a₀ : Fin N}

variable {u : Launch e q} {a : Receipt e q} {d₀ : Contour e}
    {M M' : Ramp.Rack.ListAt} {G : Grid F}

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}


structure Edition (d₀ : Contour e) (Z₀ : TagTree.Array)
    (P : ∀ q, Receipt e q → Prop) (n : ℕ) (v₀ : Dossier F) : Prop where
  inherited : TagTree.Agrees Z₀ v₀.2.1 e.level
  leaves : Identifies e.a v₀.2.1 m
  raw : ∀ q c, ∀ i ∈ Torch.region e.p q c,
    v₀.2.2.1 (Torch.code q.val c) (Epoch.raw e.code i.val) = e.Ψ (Torch.code q.val c) (axis F i)
  trial : ∀ q, root e.p q → n ≤ e.room q → ∀ r, under e.p q r →
    ∀ c i, i ∈ Torch.region e.p r c → Torch.Hears e.p e.Ψ r c v₀.2.2.1 (e.uid i)
      (Flock.settled e.p d₀.Y n i)
  records : ∀ q, Flock.reached e.p q n → ∃ a, Published d₀ v₀ a ∧ P q a

namespace Edition
variable (v : Edition d₀ Z₀ P n v₀)
include v

theorem change {P' : ∀ q, Receipt e q → Prop} (t : ∀ q a, P q a → P' q a) :
    Edition d₀ Z₀ P' n v₀ := by
  refine { v with records := ?_ }
  intro q g
  obtain ⟨a,h,m⟩ := v.records q g
  exact ⟨a,h,t _ _ m⟩

theorem skip (h : ∀ q, root e.p q → e.room q ≠ n) : Edition d₀ Z₀ P (n+1) v₀ := by
  refine {v with trial := ?_, records := ?_}
  · intro q q₂ l r u c i w
    rw [Flock.unchanged (fun z t e => (h z t e).elim)]
    exact v.trial q q₂ (Nat.le_of_succ_le l) r u c i w
  intro q t
  exact v.records q ⟨t.1,lt_of_le_of_ne (Nat.le_of_lt_succ t.2) (h q t.1)⟩
end Edition

namespace Edition
variable (v : Edition d₀ Z₀ P (e.room q) v₀)
    (y : Issuing v₀ a) (g : Match (d₀.save a) a)

include v y g

theorem record (z : e.stop q ≤ e.last q) (b : P q a) :
    Edition (d₀.save a) Z₀ P (e.room q+1) (file v₀ q.val a.state) := by
  have r₀ := g.root
  refine ⟨fun i h => (y.agrees i (h.trans_le (e.level_le q))).trans (v.inherited i h),
    v.leaves.grow y.agrees (e.enough.trans (e.level_le q)),?_,?_,?_⟩
  · intro r c i m
    rw [y.grid_eq,a.other_raw,y.grid]
    exact v.raw r c i m
  · intro r r₁ l t h d i m
    rw [y.grid_eq]
    by_cases k : i ∈ Body e.p q
    · rw [Scene.room,Flock.step g.root k,g.full]
      intro z b w
      exact a.emits_row k z b (Flock.ready_future r₁ r₀ h l k m w)
    rw [Flock.unchanged (fun u u₁ eq => by rw [Flock.ticket_inj _ eq];exact k),
      Flock.preserves e.p (d₀.previous_Y a _ le_rfl)]
    intro z b w
    rw [a.other_key k,y.grid]
    exact v.trial r r₁ (Nat.le_of_succ_le l) t h d i m z b w
  intro r h
  rcases (Nat.le_of_lt_succ h.2).lt_or_eq with m|m
  · obtain ⟨u,w,t⟩ := v.records r ⟨h.1,m⟩
    exact ⟨u,w.prior y r₀ m,t⟩
  obtain rfl := Flock.ticket_inj e.p m
  exact ⟨a,y.published g z,b⟩

end Edition
end NR15.Flag.Aux.Vessel.Win
