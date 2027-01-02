import NR15.Flag.TransferTime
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

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


section
variable {p' : Level.Sound N x}
def branch (p' : Level.Sound N x) (q : Slot x) (i : Fin N) :=
  ∃ j r, under p' q j ∧ Child p' j r ∧ rank p' r < rank p' q ∧ i ∈ Body p' r

theorem branch_of (q₁ : root p' q) (u : under p' q q₀) (b : a₀ ∈ Body p' q₀)
    (h : Flock.reached p' r (Flock.ticket p' q)) (m : a₀ ∈ Body p' r) :
    branch p' q₀ a₀ := by
  let H (v : Slot x) := under p' q₀ v ∨
    ∃ j s, under p' q₀ j ∧ Child p' j s ∧ rank p' s < rank p' q₀ ∧ Body p' v ⊆ Body p' s
  have g : ∀ j k, Child p' j k → H j → H k := by
    rintro j k c (d|⟨t,s,i,l,h,m⟩)
    · rcases (within_rank c.sub).lt_or_eq with f|f
      · exact .inr ⟨j,k,d,c,f.trans_eq d.2.1.symm,Subset.rfl⟩
      exact .inl (d.trans (line.under ⟨c,f.symm⟩))
    exact .inr ⟨t,s,i,l,h,c.sub.trans m⟩
  obtain ⟨l,v,_⟩ := Flock.earlier h.1 q₁ m u b h.2
  rcases Flock.descendants g v (.inl (under.self _ _)) with t|⟨j,s,i,k,w,y⟩
  · exact (l.ne t.2.1.symm).elim
  exact ⟨j,s,i,k,w,y m⟩

theorem untouched (q₁ : root p' q) (u : under p' q q₀) (b : a₀ ∈ Body p' q₀)
    (h : ¬branch p' q₀ a₀) (Y : Slot x → Fin N → Fin N → F) :
    Flock.settled p' Y (Flock.ticket p' q) a₀ = axis F a₀ :=
  Flock.settled_empty (fun _ r m => h (branch_of q₁ u b r m)) Y
end

namespace Change
variable (g : Change e₂ e evt hits α π)
    (lifted : Lift e₂.p e.p evt α j₂ q₀)
include g lifted

theorem below_old (l : under e₂.p j₂ r₂) :
    ∃ r, under e.p q₀ r ∧ Lift e₂.p e.p evt α r₂ r := by
  have h := lifted.slice e₂.p e.p e₂.env.inc g.kept l.time
  rw [cell_here l] at h
  exact ⟨_,(Ridge.current (l.time.trans_eq (lifted.time e₂.p e.p e₂.env.inc g.kept))).1,h⟩

theorem below_new (l : under e.p q₀ r) :
    ∃ r₂, under e₂.p j₂ r₂ ∧ Lift e₂.p e.p evt α r₂ r := by
  have y := l.time.trans_eq (lifted.time e₂.p e.p e₂.env.inc g.kept).symm
  have h := lifted.slice e₂.p e.p e₂.env.inc g.kept y
  rw [cell_here l] at h
  exact ⟨_,(Ridge.current y).1,h⟩

theorem branches (i : Fin N₂) (w : a₀ = α i) (b : i ∈ Body e₂.p j₂)
    (m : branch e.p q₀ a₀) : branch e₂.p j₂ i := by
  obtain ⟨j,r,u,c,v,h⟩ := m
  obtain ⟨j',m,l⟩ := g.below_new lifted u
  obtain ⟨r',f,y⟩ := l.child_back e₂.p e.p e₂.env.inc g.kept c
  rw [← y.body e₂.p e.p e₂.env.inc g.kept] at h
  obtain ⟨i',h,z⟩ := mem_image.mp h
  obtain rfl := (lifted.inj e₂.p e.p e₂.env.inc g.kept) (m.2.2 (f.sub h)) b (z.trans w)
  rw [lifted.level e₂.p e.p e₂.env.inc g.kept,y.level e₂.p e.p e₂.env.inc g.kept] at v
  exact ⟨j',r',m,f,v,h⟩

theorem paired_full (r₀ : root e₂.p j₂) (r₁ : root e.p q₀) :
    Ridge.paired e₂.p e.p evt α j₂ q₀ ∧
    startAt e₂ e evt α q₀ = e.len q₀ ∧ startAt e₂ e evt α q₀ = e₂.len j₂ := by
  have h := exists_pair e₂.p e.p e₂.env.inc g.kept (under.self _ _) (under.self _ _) lifted
  have l : priorB e₂ e evt α q₀ = pos e.p q₀ + 1 :=
    (g.new_cache.bound _).antisymm (lifted.pos_base e₂.p e.p e₂.env.inc g.kept r₁ (under.self _ _))
  have l₂ := (g.length r₀ r₁ h).trans (l.trans (congrArg Nat.succ
    (lifted.time e₂.p e.p e₂.env.inc g.kept).symm))
  refine ⟨h,?_,?_⟩
  · rw [startAt,l]; rfl
  rw [← g.elapsed r₀ r₁ h,left,l₂];rfl
end Change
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

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)

def Echo (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂) (q : Slot x) (a : Receipt e q) :=
  ∀ q₂ (r₀ : root e₂.p q₂), Ridge.paired e₂.p e.p evt α q₂ q →
    Warm.Recalled x₂ evt α π (D.book q₂ r₀).T a.T (D.book q₂ r₀).D a.D (startAt e₂ e evt α q)

structure Same (π : (Fin N₂ → F) →ₗ[F] (Fin N → F))
    (a₂ : Receipt e₂ q₂) (a : Receipt e q) : Prop where
  card : a.card.1 = a₂.card.1
  send : ∀ c i v, a₂.arms c i v → a.arms c i (π v)
  physical : ∀ i ∈ Body e₂.p q₂, a.Y (α i) = π (a₂.Y i)

include g in
theorem together (r₀ : root e₂.p q₂) (r₁ : root e.p q)
    (t : Lift e₂.p e.p evt α q₂ q) (w : g.Echo D q a) : Same (α:=α) π (D.book q₂ r₀) a := by
  obtain ⟨v,l,k⟩ := g.paired_full t r₀ r₁
  have u := w _ r₀ v
  rw [l] at u
  have len := k.symm.trans l
  refine ⟨?_,?_,?_⟩
  · rw [Receipt.packet_eq,Receipt.packet_eq]
    have h : a.out.packet = (a.T (e.len q)).list := by rw [a.done.index];rfl
    rw [h,u.packets _ le_rfl,← len,(D.book q₂ r₀).done.index]
    rfl
  · intro c i v b
    apply (u.stable c i _).mpr
    exact ⟨v,by rw [← len];exact b,rfl⟩
  intro i b
  unfold Receipt.Y
  rw [len]
  exact u.value i (by rw [← len,(D.book q₂ r₀).full_area];exact b)

variable {a' : Receipt e r}
include g in
theorem child_result (u : under e₂.p q₂ j₂) (u' : under e.p q q₀)
    (t : Lift e₂.p e.p evt α j₂ q₀)
    (c : Child e₂.p j₂ r₂) (d : Child e.p q₀ r) (l : rank e₂.p r₂ < rank e₂.p j₂)
    (w : Lift e₂.p e.p evt α r₂ r) :
    root e₂.p r₂ ∧ root e.p r ∧ rank e₂.p r₂ < rank e₂.p q₂ ∧ rank e.p r < rank e.p q := by
  have b : rank e.p r < rank e.p q₀ := by
    rw [t.level e₂.p e.p e₂.env.inc g.kept,w.level e₂.p e.p e₂.env.inc g.kept]
    exact l
  exact ⟨Flock.branch c l,Flock.branch d b,l.trans_eq u.2.1.symm,b.trans_eq u'.2.1.symm⟩

structure Status (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)
    (q₂ : Slot x₂) (q : Slot x) (u : Launch e q) (d : Contour e) (v : Dossier F) : Prop where
  old : root e₂.p q₂
  now : Ready d u
  hist : Edition d v₂.1.2.1 (g.Echo D) (e.room q) v
  cards : u.z = v.1
  map_axes : ∀ i, Aux.survives x₂ evt i → π (axis F i) = axis F (α i)

namespace Status
variable {g D} (ctx : g.Status D q₂ q u d₀ v₀)
include ctx

theorem child (r₀ : root e₂.p r₂) (r₁ : root e.p r) (k : rank e.p r < rank e.p q)
    (t : Lift e₂.p e.p evt α r₂ r) :
    ∃ a' : Receipt e r, Published d₀ v₀ a' ∧ Same (α:=α) π (D.book r₂ r₀) a' := by
  obtain ⟨a',b,h⟩ := ctx.hist.records r ⟨r₁,Flock.lower k⟩
  exact ⟨a',b,g.together D r₀ r₁ t h⟩

theorem supplied (m : under e₂.p q₂ j₂) (n : under e.p q q₀)
    (t : Lift e₂.p e.p evt α j₂ q₀) :
    Supplied e₂.p e.p evt α π j₂ q₀ (D.book q₂ ctx.old).u.Q u.Q e₂.code
      (D.book q₂ ctx.old).u.z u.z := by
  constructor
  · intro i h
    have s := t.survives e₂.p e.p e₂.env.inc g.kept (Fold.shrink _ _ h)
    refine ⟨axis F i,(D.book q₂ ctx.old).u.ready.outside.raw _ _ ?_,?_⟩
    · exact Or.inl rfl
    rw [ctx.map_axes _ s,← g.leg.raw i s]
    exact u.ready.outside.raw _ _ (Or.inl rfl)
  intro j k c d l w
  obtain ⟨r₀,r₁,o,r⟩ := g.child_result m n t c d l w
  obtain ⟨a,h,p⟩ := ctx.child r₀ r₁ r w
  rw [ctx.cards,h.card,← (D.published q₂ ctx.old).earlier _ r₀ (Flock.lower o),
    (D.published j r₀).card]
  refine ⟨p.card,?_⟩
  intro i b
  rw [Receipt.packet_eq] at b
  obtain ⟨z,u'⟩ : ∃ z, cargo e₂.E (D.book j r₀).out false i z := ⟨_,b,rfl⟩
  have y := (D.book j r₀).belongs u'
  rw [ctx.now.guest,(D.published q₂ ctx.old).guest]
  exact ⟨z,.inr ⟨j,r₀,o,by rw [(D.published j r₀).arms];exact y⟩,
    .inr ⟨k,r₁,r,by rw [h.arms];exact p.send _ _ _ y⟩⟩
end Status
end Change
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

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Change.Status
variable {g : Change e₂ e evt hits α π} {D : Ledger e₂ v₂}
  (ctx : g.Status D q₂ q u d₀ v₀)
include ctx

theorem physical (m : under e₂.p q₂ j₂) (n : under e.p q q₀)
    (t : Lift e₂.p e.p evt α j₂ q₀) (i : Fin N₂) (h : i ∈ Body e₂.p j₂) :
    u.Y (α i) = π ((D.book q₂ ctx.old).u.Y i) := by
  have y : α i ∈ Body e.p q₀ := by
    rw [← t.body e₂.p e.p e₂.env.inc g.kept]
    exact mem_image_of_mem _ h
  rw [ctx.now.rows _ (n.2.2 y),(D.published q₂ ctx.old).rows _ (m.2.2 h)]
  by_cases b : branch e₂.p j₂ i
  · obtain ⟨j,a,h',c,l,v⟩ := b
    obtain ⟨k,k',f⟩ := g.below_old t h'
    obtain ⟨a',w⟩ := relocate e₂.p e.p e₂.env.inc g.kept
      (f.child_kept e₂.p e.p e₂.env.inc g.kept c)
    have d := f.child e₂.p e.p e₂.env.inc g.kept c w
    obtain ⟨r₀,r₁,o,r⟩ := g.child_result (m.trans h') (n.trans k') f c d (l.trans_eq h'.2.1) w
    obtain ⟨A,p,z⟩ := ctx.child r₀ r₁ r w
    have v' : α i ∈ Body e.p a' := by
      rw [← w.body e₂.p e.p e₂.env.inc g.kept]; exact mem_image_of_mem _ v
    have o₁ : Flock.settled e₂.p D.data.Y (e₂.room q₂) i = D.data.Y a i :=
      Flock.settled_top ⟨r₀,Flock.lower o⟩ v
        (fun _ y m' => Flock.direct ctx.old (m.trans h') c o v y m') _
    have o₂ : Flock.settled e.p d₀.Y (e.room q) (α i) = d₀.Y a' (α i) :=
      Flock.settled_top ⟨r₁,Flock.lower r⟩ v'
        (fun _ y m' => Flock.direct ctx.now.root (n.trans k') d r v' y m') _
    rw [o₁,o₂,p.entire,(D.published a r₀).entire]
    exact z.physical i v
  have k : ¬branch e.p q₀ (α i) := fun m => b (g.branches t i rfl h m)
  exact (untouched ctx.now.root n y k d₀.Y).trans
    (((congrArg π (untouched ctx.old m h b D.data.Y)).trans
      (ctx.map_axes _ (t.survives e₂.p e.p e₂.env.inc g.kept h))).symm)

theorem links : g.Links (D.book q₂ ctx.old) u :=
  fun _ _ m n t => ⟨ctx.supplied m n t,fun i b => ctx.physical m n t i (Fold.shrink _ _ b)⟩
end Change.Status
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

variable {N₂ m₂ : ℕ} {x₂ : Cabinet F} {e₂ : Scene F N₂ m₂ x₂}
    {q₂ j₂ r₂ z₂ : Slot x₂} {α : Fin N₂ → Fin N}
    {π : (Fin N₂ → F) →ₗ[F] (Fin N → F)} {evt : Log} {hits : Set (Fin N₂)}
    {v₂ : Sweep.Output F} {D₂ : Ledger e₂ v₂}
    {a₂ : Receipt e₂ q₂}


namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)
    (c₂ : Complete e₂.p) (c₁ : Complete e.p)

theorem shift (m : Base (g.retain D) d₀) (q : Slot x) :
    d₀.t q = startAt e₂ e evt α q := m.start q

include c₂ c₁
set_option maxHeartbeats 1000000 in
theorem supply (map_axes : ∀ i, Aux.survives x₂ evt i → π (axis F i) = axis F (α i)) :
    SupplyAll (g.retain D) v₂.1.2.1 (past x₂ x evt v₂) (g.Echo D) := by
  intro q d v u m h j cards tags grid
  have k : d.b q = priorB e₂ e evt α q := congrFun m.height q
  have l := g.schedule j.root
  have limit : e.stop q ≤ e.last q := l.endAt e.fit.dim (under.self _ _)
  have length := g.lengths c₂ c₁ q v₂
  by_cases b : priorB e₂ e evt α q = 0
  · have y := g.vacant D j.root b
    have z : Vacant d q := ⟨k.trans b,(congrFun m.C _).trans y.2⟩
    have t := d.warm.mpr z.1
    rw [← show d.t q = time e.p q (priorB e₂ e evt α q) from g.shift D m q,t] at l
    obtain ⟨u₀,s⟩ := Win.vacant j z cards tags grid (length.symm.trans b) l
    refine ⟨u₀,s,limit,?_⟩
    intro a _ _ _ q₂ r₀ w
    exact ((g.positive r₀ j.root w).ne' ((g.shift D m _).symm.trans t)).elim
  obtain ⟨q₂,r₀,p⟩ := g.before (Nat.pos_of_ne_zero b)
  have ctx : g.Status D q₂ q u d v := ⟨r₀,j,h,cards,map_axes⟩
  have inherit₀ : TagTree.Agrees v₂.1.2.1 u.Z e.level := by rw [tags];exact h.inherited
  obtain ⟨T,A,x₀,inv,replay,recall⟩ := g.copy (D.published q₂ r₀) inherit₀ j.root p ctx.links
  obtain ⟨w,z⟩ := g.matching D r₀ j.root p recall.toRange
  have t := g.shift D m q
  let u₀ : Starter d u := ⟨evt.1,(D.book q₂ r₀).w.2,T,A,x₀,by rw [t];exact inv,
    by rw [t];exact replay,
    by rw [m.C,t,ite_eq_right (g.positive r₀ j.root p).ne'];exact w,
    by rw [m.W,t,k];exact z⟩
  refine ⟨u₀,⟨j,cards,tags,grid,rfl,(g.old_record r₀ p c₂ c₁ D).symm,
    k.trans length⟩,limit,?_⟩
  intro a _ _ keep j₂ r₂ r
  obtain rfl := g.unique r₀ p ⟨r₂,r⟩
  rw [t] at keep
  exact recall.more keep
end Change
end NR15.Flag.Aux.Vessel.Win
