import NR15.Flag.TransitTimed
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

variable {v₀ : Dossier F} {Z₀ : TagTree.Array}
  {P : ∀ q, Receipt e q → Prop}

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}


namespace Scene
variable (e)
def depart (d : Bool) (prior : Sweep.Past F) (v : Sweep.Output F) :=
  (e.atStep prior (if d then e.duration else 0) v,e.duration)

theorem trace.fly {e : Scene F N m x} {f : Slot x → ℝ} (h : e.trace p d prior f e.duration v y) :
    Sweep.fly d p (e.depart d prior v) y (e.bill f e.duration+1) := by
  obtain ⟨t,w,h⟩ := h
  exact ⟨_,t,w,by linarith⟩

theorem total (f : Slot x → ℝ) :
    e.bill f e.duration = (e.duration : ℝ) + ∑ q ∈ roots e.p, f q := by
  have h : (fun q => Flock.reached e.p q e.duration) = root e.p := by
    ext q
    exact ⟨fun v => v.1,e.reached q⟩
  unfold bill
  congr 1
  refine sum_congr ?_ (fun _ _ => rfl)
  ext q
  simp only [mem_filter,mem_univ,true_and,root_iff]
  exact Iff.of_eq (congrFun h q)
end Scene

namespace Contour
variable (d₀)
theorem arms : d₀.present e.duration = d₀.A :=
  funext fun q => ite_eq_left (e.bounded q)
theorem rows : d₀.physical e.duration = Flock.settled e.p d₀.Y e.duration := by
  have h : Flock.front e.p d₀.b e.duration = Flock.front e.p (fun _ => 0) e.duration :=
    funext fun q => (Flock.before (e.bounded q)).trans (Flock.before (e.bounded q)).symm
  have k : Flock.roll e.p d₀.Y d₀.W e.duration = d₀.Y := funext fun q => ite_eq_left (e.bounded q)
  rw [physical,Flock.imageAt,h,k];rfl
end Contour

structure Ledger (e : Scene F N m x) (v : Sweep.Output F) where
  data : Contour e
  book : ∀ q, root e.p q → Receipt e q
  published : ∀ q h, Published data v.1 (book q h)
  leaves : Identifies e.a v.1.2.1 m
  trunk : data.describes e.duration v.2.1
  ready : data.valid e.duration v.2.2

namespace Ledger
variable (D : Ledger e v) {b : Slot x → ℕ} (h : Flock.Cache e.p b)

def point (f : ∀ q, Receipt e q → ℝ) (q : Slot x) :=
  if r : root e.p q then f q (D.book q r) else 0
def write (b : Slot x → ℕ) := D.point (fun q a => a.charge (time e.p q (b q)))
def refund (b : Slot x → ℕ) := D.point (fun q a => a.cost (time e.p q (b q)))
def W (b : Slot x → ℕ) (q : Slot x) :=
  if r : root e.p q then rowsAt (D.book q r).T (time e.p q (b q)) else 0
def cells (b : Slot x → ℕ) (q : Slot x) : Mix.Reg F N :=
  if r : root e.p q then if time e.p q (b q) = 0 then ⊥
    else cabinet (D.book q r).T (time e.p q (b q)) else ⊥
def keep : Contour e := { D.data with b := b, cache := h, W := D.W b, C := D.cells b }

theorem cuts (r : root e.p q) : Match (D.keep h) (D.book q r) := by
  have z := D.published q r
  refine ⟨⟨z.root,z.guest,z.rows⟩,z.entire,z.arms,?_,?_⟩
  · change D.cells b q = _
    rw [cells,dite_eq_left r]; rfl
  intro i _
  change D.W b q i = _
  rw [W,dite_eq_left r]; rfl

theorem sent (keys : ∀ q, root e.p q → b q = prior.1.2 q.val) :
    Scene.Sent (D.keep h) v.1 prior (D.refund b) := by
  intro q r
  refine ⟨_,D.cuts h r,(D.published q r).state,keys q r,?_⟩
  rw [refund,point,dite_eq_left r];rfl

theorem erase (keys : ∀ q, root e.p q → b q = prior.1.2 q.val) :
    ∃ y : Cargo F, (D.keep h).describes 0 y.1 ∧ (D.keep h).valid 0 y.2 ∧
      Sweep.fly true e.undo (e.depart true prior v) (v.1,y)
        (e.bill (D.refund b) e.duration+1) := by
  have a : (D.keep h).present e.duration = D.data.present e.duration := by
    rw [Contour.arms,Contour.arms];rfl
  have k : (D.keep h).physical e.duration = D.data.physical e.duration := by
    rw [Contour.rows,Contour.rows];rfl
  obtain ⟨y,z,m,t⟩ := Scene.rewind (M:=v.2.1) (G:=v.2.2) (D.sent h keys)
    (le_refl e.duration) (by rw [Contour.describes,a];exact D.trunk)
      (by rw [Contour.valid,Contour.lot,a,k];exact D.ready)
  exact ⟨y,z,m,t.fly⟩
end Ledger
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

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}


namespace Scene
theorem launch_all (s : SupplyAll d₀ Z₀ prior P) (h : Edition d₀ Z₀ P 0 v₀)
    (m₀ : d₀.describes 0 M) (g : d₀.valid 0 G) :
    ∃ (y : Sweep.Output F) (D : Ledger e y), TagTree.Agrees Z₀ y.1.2.1 e.level ∧
      (∀ q z, P q (D.book q z)) ∧
      Sweep.fly false e.build (e.depart false prior (v₀,M,G)) y
        (e.bill (D.write d₀.b) e.duration+1) := by
  obtain ⟨d,f,y,_,j,k,l,t⟩ := issue s h m₀ g (le_refl e.duration)
  choose a z r w using fun q (u : root e.p q) =>
    (show ∃ a, Published d y.1 a ∧ P q a ∧ a.charge (d₀.t q) = f q from
      j.records q (e.reached q u))
  let D : Ledger e y := ⟨d,a,z,j.leaves,k,l⟩
  have q : e.bill (D.write d₀.b) e.duration = e.bill f e.duration := by
    rw [total,total]
    congr 1
    exact sum_congr rfl fun q h => by
      have g := root_iff.mp h
      rw [Ledger.write,Ledger.point,dite_eq_left g]
      exact w q g
  exact ⟨y,D,j.inherited,r,by rw [q];exact t.fly⟩
end Scene

namespace Ledger
variable (D : Ledger e v)
def meter : Meter e.p where
  time := time e.p
  rule := fun q => if h : root e.p q then Ramp.law (D.book q h).D else fun _ _ _ => False
  regular := regular e.p

theorem law (r : root e.p q) : D.meter.rule q = Ramp.law (D.book q r).D := by
  rw [meter];dsimp only;rw [dite_eq_left r]

theorem account (r : root e.p q) (b : Slot x → ℕ) :
    D.write b q = (D.book q r).charge (time e.p q (b q)) ∧
    D.refund b q = (D.book q r).cost (time e.p q (b q)) := by
  rw [write,refund,point,point,dite_eq_left r,dite_eq_left r]; exact ⟨rfl,rfl⟩
end Ledger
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

variable {prior : Sweep.Past F} {v y : Sweep.Output F} {p : Sweep.Route F}
  {w : ℝ}


def Vacant (d₀ : Contour e) (q : Slot x) := d₀.b q = 0 ∧ d₀.C q = ⊥

theorem vacant (g : Ready d₀ u) (k : Vacant d₀ q)
    (cards : u.z = v₀.1) (tags : u.Z = v₀.2.1) (grid : u.L = v₀.2.2.1)
    (p : prior.1.2 q.val = 0) (s : Schedule e.p e.stamp q e.moment 0) :
    ∃ u₀ : Starter d₀ u, Fed d₀ v₀ prior u₀ := by
  have h := d₀.warm.mpr k.1
  have m := e.env.fresh u.ready (e.first q) u.skiff u.clear s.start
  let T := fun _ : ℕ => Ramp.refill e.p q e.K e.stamp 0 e.E u.seed
  let D := resting u.seed.pivot (T 0)
  refine ⟨⟨prior.2.1,known prior q,T,D,u.init,?_,?_,?_,?_⟩,g,cards,tags,grid,rfl,rfl,k.1.trans p.symm⟩
  · rw [h];exact m
  · rw [h,Scene.tally,Warm.tally_zero,zero_add]
    exact Warm.nil .. 
  · rw [h,ite_eq_left rfl];exact k.2
  intro i m
  rw [k.1,Flock.vacant] at m
  exact (notMem_empty _ m).elim

namespace Scene
variable (e)
def empty : Contour e := ⟨fun _ => 0,Flock.cold e.p,0,fun _ => ⊥,0,fun _ => ⊥⟩
theorem opens_all (Z₀ : TagTree.Array) (k : e.stamp = slotNo e.p) (n : e.moment = 0)
    (p : ∀ q : Slot x, prior.1.2 q.val = 0) :
    SupplyAll e.empty Z₀ prior (fun _ _ => True) := by
  intro q d v u h _ g cards tags grid
  have m : Schedule e.p e.stamp q e.moment 0 := by rw [k,n];exact initial_schedule g.root
  have l : Vacant d q := ⟨congrFun h.height q,congrFun h.C q⟩
  obtain ⟨u₀,t⟩ := vacant g l cards tags grid (p q) m
  exact ⟨u₀,t,m.endAt e.fit.dim (under.self _ _),fun _ _ _ _ => trivial⟩

def Trials (v : Dossier F) : Prop := ∀ q : Slot x, ∀ c i, i ∈ Torch.region e.p q c →
  v.2.2.1 (Torch.code q.val c) (Epoch.raw e.code i.val) = e.Ψ (Torch.code q.val c) (axis F i) ∧
  v.2.2.1 (Torch.code q.val c) (e.uid i) = e.Ψ (Torch.code q.val c) (axis F i)

theorem first_edition (d : Contour e) (P : ∀ q, Receipt e q → Prop) (v : Dossier F)
    (h : Identifies e.a v.2.1 m) (k : e.Trials v) :
    Edition d v.2.1 P 0 v := by
  refine ⟨fun _ _ => rfl,h,fun q c i m => (k q c i m).1,?_,fun _ u => (Nat.not_lt_zero _ u.2).elim⟩
  intro q _ _ r _ c i m y z a
  rw [Flock.settled_empty (fun _ u => (Nat.not_lt_zero _ u.2).elim)]
  exact (k y z i (a.dom m)).2

end Scene
end NR15.Flag.Aux.Vessel.Win
