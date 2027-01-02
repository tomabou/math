import NR15.Flag.TransitWalk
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

def duration := Flock.count e.K x

def atStep (prev : Sweep.Past F) (n : ℕ) (v : Sweep.Output F) : Sweep.Input F :=
  (((e.settings,prev),n),v)

def bill (f : Slot x → ℝ) (n : ℕ) :=
  (n : ℝ) + ∑ q ∈ univ.filter (fun q => Flock.reached e.p q n), f q

theorem zero (f : Slot x → ℝ) : e.bill f 0 = 0 := by simp [bill,Flock.reached]

def Idle (n : ℕ) := ∀ q, root e.p q → e.room q ≠ n

theorem bounded (q : Slot x) : e.room q < e.duration := Flock.bounded e.p q e.fit.dim

theorem reached (q : Slot x) (h : root e.p q) : Flock.reached e.p q e.duration :=
  ⟨h,e.bounded q⟩

variable {e}

theorem bill_idle (m : e.Idle n) (f : Slot x → ℝ) :
    e.bill f (n+1) = e.bill f n + 1 := by
  have r : (fun q => Flock.reached e.p q (n+1)) = (fun q => Flock.reached e.p q n) := by
    ext q
    unfold Flock.reached
    exact and_congr_right fun h => ⟨fun b => lt_of_le_of_ne (Nat.le_of_lt_succ b)
      (m q h),fun l => l.trans (Nat.lt_succ_self n)⟩
  unfold bill
  simp only [r,Nat.cast_add,Nat.cast_one]
  ring

theorem bill_new (h : root e.p q) (f f' : Slot x → ℝ)
    (t : ∀ z, z ≠ q → f' z = f z) :
    e.bill f' (e.room q+1) = e.bill f (e.room q) + f' q + 1 := by
  let a : Finset (Slot x) := univ.filter (fun z => Flock.reached e.p z (e.room q))
  have u : q ∉ a := by
    intro z;exact (lt_irrefl (e.room q)) (Finset.mem_filter.mp z).2.2
  have y : univ.filter (fun z => Flock.reached e.p z (e.room q+1)) = insert q a := by
    apply Finset.ext
    intro z
    unfold a
    rw [Finset.mem_filter,Finset.mem_insert,Finset.mem_filter]
    simp only [mem_univ,true_and,Flock.reached]
    constructor
    · rintro ⟨m,j⟩
      exact (Nat.le_of_lt_succ j).lt_or_eq.elim (fun l => .inr ⟨m,l⟩)
        fun l => .inl (Flock.ticket_inj _ l)
    rintro (rfl|⟨m,j⟩)
    · exact ⟨h,lt_add_one _⟩
    exact ⟨m,Nat.lt_succ_of_lt j⟩
  have b : ∑ z ∈ a, f' z = ∑ z ∈ a, f z := sum_congr rfl
    fun _ l => t _ (fun e => u (e ▸ l))
  unfold bill
  rw [y,sum_insert u,b,Nat.cast_add,Nat.cast_one]
  dsimp only [a]
  ring

def now (d : Bool) (n : ℕ) := if d then n+1 else n

theorem hit (h : root e.p q) (a : p (e.call prior q v.1 v.2.1 v.2.2) y w)
    (l : 1 ≤ w) (d : Bool) : Sweep.stage d p (e.atStep prior (now d (e.room q)) v)
      (e.atStep prior (now (!d) (e.room q)) y) w := by
  have b : Sweep.checkAt d (e.atStep prior (now d (e.room q)) v) = (index x,e.room q) := by
    cases d <;> rfl
  refine ⟨l,fun _ => ⟨l,by cases d <;> rfl,?_⟩,fun r => (r ?_).elim⟩
  · unfold Sweep.visit
    rw [b,Scene.room,Flock.main]
    exact a
  unfold Sweep.active
  rw [b]
  exact (Flock.launch _ _ (e.bounded q)).mpr ⟨q,h,rfl⟩

theorem miss (m : e.Idle n) (t : n < e.duration) (prior : Sweep.Past F)
    (v : Sweep.Output F) (p : Sweep.Route F) (d : Bool) :
    Sweep.stage d p (e.atStep prior (now d n) v) (e.atStep prior (now (!d) n) v) 1 := by
  refine ⟨le_rfl,?_,fun _ => by cases d <;> rfl⟩
  have b : Sweep.checkAt d (e.atStep prior (now d n) v) = (index x,n) := by cases d <;> rfl
  intro j
  rw [Sweep.active,b,Flock.launch e.p n t] at j
  obtain ⟨q,h,y⟩ := j
  exact (m q h y).elim
end Scene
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


namespace Contour
variable (absent : e.Idle n)
include absent

theorem skipped (r : Slot x) (v : root e.p r) :
    d₀.present (n+1) r = d₀.present n r := by
  simp only [present,Flock.lineUp,Flock.limits (show Flock.ticket e.p r ≠ n from absent r v)]

theorem inert : d₀.describes (n+1) M ↔ d₀.describes n M := by
  constructor
  · intro v
    exact ⟨fun q h => by rw [← skipped absent q h];exact v.branch _ h,v.other⟩
  intro v
  exact ⟨fun q h => by rw [skipped absent q h];exact v.branch _ h,v.other⟩

theorem lot_idle : d₀.lot (n+1) = d₀.lot n := by
  have v : d₀.physical (n+1) = d₀.physical n :=
    funext fun _ => Flock.unowned d₀.cache (fun r h e => (absent r h e).elim)
  have g : Flock.pool e.p (d₀.present (n+1)) (fun _ => True) =
      Flock.pool e.p (d₀.present n) (fun _ => True) := by
    ext c j x
    exact exists_congr fun q => and_congr_right fun h => by rw [skipped absent q h]
  unfold lot Flock.lot Flock.stock
  rw [v,g]

theorem same : d₀.valid (n+1) G ↔ d₀.valid n G := by rw [valid,valid,lot_idle absent]
end Contour

namespace Scene
variable {f : Slot x → ℝ}

def undo (e : Scene F N m x) := Sweep.undo (F:=F) e.δ
def build (e : Scene F N m x) := Sweep.advance (F:=F) e.C e.δ
def trace (e : Scene F N m x) (p : Sweep.Route F) (d : Bool) (prior : Sweep.Past F)
    (f : Slot x → ℝ) (n : ℕ) (v y : Sweep.Output F) :=
  ∃ t, Run.Walk (Sweep.stage d p) (e.atStep prior (if d then n else 0) v)
    (e.atStep prior (if d then 0 else n) y) t n ∧ t ≤ e.bill f n

def Sent (d₀ : Contour e) (v₀ : Dossier F) (prior : Sweep.Past F) (f : Slot x → ℝ) :=
  ∀ q, root e.p q → ∃ a : Receipt e q, Match d₀ a ∧ v₀.2.2.2 q.val = a.state ∧
    d₀.b q = prior.1.2 q.val ∧ a.cost (d₀.t q) = f q

theorem rewind (hs : Sent d₀ v₀ prior f) (b : n ≤ e.duration)
    (m₀ : d₀.describes n M) (g : d₀.valid n G) :
    ∃ y : Cargo F, d₀.describes 0 y.1 ∧ d₀.valid 0 y.2 ∧
      e.trace e.undo true prior f n (v₀,M,G) (v₀,y) := by
  induction n generalizing M G with
  | zero => exact ⟨(M,G),m₀,g,0,.nil _,(e.zero f).ge⟩
  | succ n ih =>
    by_cases h : e.Idle n
    · obtain ⟨y,r,s,t,v,j⟩ := ih (Nat.le_of_succ_le b) ((Contour.inert h).mp m₀) ((Contour.same h).mp g)
      refine ⟨y,r,s,1+t,.cons (miss h b prior _ _ true) v,?_⟩
      rw [bill_idle h,add_comm]
      linarith
    unfold Idle at h
    push Not at h
    obtain ⟨q,z,rfl⟩ := h
    obtain ⟨a,k,s,u,l⟩ := hs q z
    obtain ⟨w,m,d,op⟩ := k.erase m₀ g s u
    obtain ⟨y,r,j,t,v,j'⟩ := ih (Nat.le_of_succ_le b) m d
    refine ⟨y,r,j,_,.cons (hit (p:=e.undo) (v:=(v₀,M,G)) z op (a.low _) true) v,?_⟩
    rw [l,bill_new z f f (fun _ _ => rfl)]
    linarith
end Scene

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


structure Base (b d : Contour e) : Prop where
  height : d.b = b.b
  W : d.W = b.W
  C : d.C = b.C
namespace Base
variable {b : Contour e}
theorem refl (b : Contour e) : Base b b := ⟨rfl,rfl,rfl⟩
theorem save (h : Base b d₀) (a : Receipt e q) : Base b (d₀.save a) := ⟨h.height,h.W,h.C⟩
theorem start (h : Base b d₀) (q : Slot x) : d₀.t q = b.t q := by rw [Contour.t,h.height];rfl
end Base

def History (b : Contour e) (P : ∀ q, Receipt e q → Prop) (f : Slot x → ℝ)
    (q : Slot x) (a : Receipt e q) := P q a ∧ a.charge (b.t q) = f q

def SupplyAll (b : Contour e) (Z₀ : TagTree.Array) (prior : Sweep.Past F)
    (P : ∀ q, Receipt e q → Prop) : Prop :=
  ∀ (q : Slot x) (d : Contour e) (v : Dossier F) (u : Launch e q),
    Base b d → Edition d Z₀ P (e.room q) v → Ready d u →
    u.z = v.1 → u.Z = v.2.1 → u.L = v.2.2.1 →
    ∃ u₀ : Starter d u, Fed d v prior u₀ ∧ e.stop q ≤ e.last q ∧
      ∀ a : Receipt e q, a.u = u → Match (d.save a) a →
      Ramp.Preserve (d.t q) u₀.T a.T u₀.D a.D (view u₀.entry).2.1 (view a.state).2.1 → P q a

namespace Edition
variable {b : Contour e} {f : Slot x → ℝ}

theorem omit_fee (h : Edition d₀ Z₀ (History b P f) n v₀) :
    Edition d₀ Z₀ P n v₀ := h.change fun _ _ u => u.1

theorem adjust (h : Edition d₀ Z₀ (History b P f) (e.room q) v₀) (t : ℝ) :
    Edition d₀ Z₀ (History b P (Function.update f q t)) (e.room q) v₀ := by
  refine {h with records := ?_}
  intro r y
  obtain ⟨a,k,l,v⟩ := h.records r y
  exact ⟨a,k,l,v.trans (Function.update_of_ne
    (show r ≠ q from fun g => y.2.ne (congrArg _ g)) _ _).symm⟩

theorem debut (h : Edition b Z₀ P 0 v₀) :
    Edition b Z₀ (History b P (fun _ => 0)) 0 v₀ :=
  {h with records := fun _ u => (Nat.not_lt_zero _ u.2).elim}
end Edition

namespace Scene
set_option maxHeartbeats 800000 in
theorem issue (s : SupplyAll d₀ Z₀ prior P) (h : Edition d₀ Z₀ P 0 v₀)
    (m₀ : d₀.describes 0 M) (g : d₀.valid 0 G) (b : n ≤ e.duration) :
    ∃ (d : Contour e) (f : Slot x → ℝ) (y : Sweep.Output F), Base d₀ d ∧
      Edition d Z₀ (History d₀ P f) n y.1 ∧ d.describes n y.2.1 ∧ d.valid n y.2.2 ∧
      e.trace e.build false prior f n (v₀,M,G) y := by
  induction n with
  | zero =>
    exact ⟨d₀,fun _ => 0,(v₀,M,G),.refl _,h.debut,m₀,g,0,.nil _,(e.zero _).ge⟩
  | succ n ih =>
    obtain ⟨d,f,⟨v,M',G'⟩,i,j,k,l,t,w,z⟩ := ih (Nat.le_of_succ_le b)
    by_cases u : e.Idle n
    · refine ⟨d,f,(v,M',G'),i,j.skip u,(Contour.inert u).mpr k,(Contour.same u).mpr l,t+1,
        w.trans (.one (miss u b prior _ _ false)),?_⟩
      rw [bill_idle u]
      linarith
    unfold Idle at u
    push Not at u
    obtain ⟨q,u,rfl⟩ := u
    obtain ⟨v',r,c,j',g'⟩ := j.prepare u
    obtain ⟨u₀,ok,clock,rule⟩ := s q d v v' i j.omit_fee r c j' g'
    obtain ⟨a,y,a₀,k₀,l₀,m₁,valid,op⟩ := ok.take k l
    have v₁ : Issuing v a := ⟨by rw [a₀,c],by rw [a₀,j'],by rw [a₀,g']⟩
    let f' := Function.update f q (a.charge (d.t q))
    have e₁ : History d₀ P f' q a :=
      ⟨rule a a₀ k₀ l₀,by rw [← i.start];symm;exact Function.update_self ..⟩
    refine ⟨d.save a,f',(file v q.val a.state,y),i.save a,
      (j.adjust _).record v₁ k₀ clock e₁,m₁,valid,t + a.charge (d.t q),
      w.trans (.one (hit (p:=e.build) (v:=(v,M',G')) u op
        ((a.low _).trans (le_max_right ..)) false)),?_⟩
    rw [bill_new u f f' (fun _ e => Function.update_of_ne e _ _)]
    have : f' q = a.charge (d.t q) := Function.update_self ..
    rw [this]
    linarith
end Scene
end NR15.Flag.Aux.Vessel.Win
