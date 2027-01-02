import NR15.Flag.DockStore
import NR15.Flag.WarmProbes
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


namespace Dock
def lift (K : ℕ) (f : Mem ℕ) (i : ℕ) :=
  if i < Zone.span K then Zone.physical K (f (i-3*K)) else i

section
variable {P : Mix.Reg F N}
def present (P : Mix.Reg F N) (i : ℕ) := ∃ c v, P c i v
structure Maps (P : Mix.Reg F N₂) (Q : Mix.Reg F N) (π : (Fin N₂ → F) →ₗ[F] (Fin N → F))
    (L : Mem ℕ) : Prop where
  send : ∀ c i v, P c i v → Q c (L i) (π v)
  from_range : ∀ c j w, Q c j w → ∃ i v, P c i v ∧ L i = j ∧ π v = w
  inj : ∀ i j, present P i → present P j → L i = L j → i = j
end
end Dock
namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)
    {i₁ : Fin N₂} {v₁ : Fin N₂ → F}
    (b : (D.keep g.old_cache).describes 0 M)
include g

theorem address (h : Dock.stay (D.keep g.old_cache) i₁) :
    Dock.lift e₂.K evt.1 (e₂.uid i₁) = e.uid (α i₁) := by
  obtain ⟨_,k⟩ := h
  have a := (g.old_hold k).1
  have s : e₂.uid i₁ < Zone.span e₂.K := by
    rw [show e₂.uid i₁ = Zone.physical e₂.K i₁.val from e₂.env.keys i₁]
    have h := i₁.isLt.trans_le e₂.fit.dim
    unfold Zone.physical Zone.span Scene.K;omega
  have r : e.K = e₂.K := g.leg.room
  rw [Dock.lift,ite_eq_left s,show e₂.uid i₁ = Zone.physical e₂.K i₁.val from e₂.env.keys i₁,
    show e.uid (α i₁) = Zone.physical e.K (α i₁).val from e.env.keys _,
    Zone.physical,Zone.physical,Nat.add_sub_cancel_left,g.kept.names _ a,r]
  rfl

theorem line (h : Dock.line (D.keep g.old_cache) c i v₁) :
    Dock.line (g.retain D) c (Dock.lift e₂.K evt.1 i) (π v₁) := by
  obtain ⟨j,k,rfl,m,rfl⟩ := h
  obtain ⟨r,v⟩ := k
  obtain ⟨s,q,t,l⟩ := g.old_hold v
  exact ⟨α j,⟨q,l⟩,(g.address D ⟨r,v⟩).symm,(g.dark c _ s).mpr m,g.row D ⟨r,v⟩⟩

theorem visible (h : Dock.line (D.keep g.old_cache) c i v₁) :
    Dock.lift e₂.K evt.1 i < Zone.span e₂.K := by
  have e' : e.K = e₂.K := g.leg.room
  exact (Dock.line_small (g.line D h)).trans_eq (congrArg _ e')

include b

theorem injective (i j : ℕ) (h : Dock.present (Dock.pack (D.keep g.old_cache)) i)
    (k : Dock.present (Dock.pack (D.keep g.old_cache)) j)
    (l : Dock.lift e₂.K evt.1 i = Dock.lift e₂.K evt.1 j) : i = j := by
  obtain ⟨c,v,h|h⟩ := h
  · rw [Dock.lift,ite_eq_right (Dock.key_high b h).not_gt] at l
    obtain ⟨d,w,k|k⟩ := k
    · exact l.trans (ite_eq_right (Dock.key_high b k).not_gt)
    exact ((g.visible D k).not_ge (l ▸ Dock.key_high b h)).elim
  obtain ⟨d,w,k|k⟩ := k
  · exact ((g.visible D h).not_ge ((Dock.key_high b k).trans_eq
      (l.trans (ite_eq_right (Dock.key_high b k).not_gt)).symm)).elim
  obtain ⟨i,h,rfl,_⟩ := h
  obtain ⟨j,k,rfl,_⟩ := k
  rw [g.address D h,g.address D k] at l
  obtain ⟨_,r⟩ := h
  obtain ⟨_,s⟩ := k
  exact congrArg e₂.uid (g.kept.injective (g.old_hold r).1 (g.old_hold s).1
    (e.keys.key_inj l))

theorem maps :
    Dock.Maps (Dock.pack (D.keep g.old_cache)) (Dock.pack (g.retain D)) π
      (Dock.lift e₂.K evt.1) := by
  refine ⟨?_,?_,g.injective D b⟩
  · rintro c i v (h|h)
    · rw [Dock.lift,ite_eq_right (Dock.key_high b h).not_gt]
      exact .inl ((g.arms D ..).mpr ⟨v,h,rfl⟩)
    exact .inr (g.line D h)
  rintro c i v (h|⟨j,⟨q,k⟩,rfl,y,rfl⟩)
  · obtain ⟨w,m,rfl⟩ := (g.arms D ..).mp h
    exact ⟨i,w,.inl m,ite_eq_right (Dock.key_high b m).not_gt,rfl⟩
  obtain ⟨r,z,m,s,rfl⟩ := g.new_hold k
  have w : Dock.stay (D.keep g.old_cache) z := ⟨r,s⟩
  exact ⟨_,_,.inr ⟨z,w,rfl,(g.dark c _ (g.old_hold s).1).mp y,rfl⟩,g.address D w,(g.row D w).symm⟩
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

namespace Receipt
variable (a)
open Crossing

theorem active (h : t ≤ e.len q) : Chamber.Live x e.V e.s (a.X t) := by
  cases t with
  | zero => rw [a.done.seed];exact a.u.skiff.ready
  | succ t =>
    obtain ⟨r,d,b⟩ := exists_beat (show t < Ridge.finish e.p q from h)
    obtain ⟨_,_,z⟩ := a.done.record_at h b
    exact z.ready

theorem pale (h : t ≤ e.len q) (v : j ∈ support (a.T t).list false)
    (w : j ∉ support (a.T t).list true) : solid e.s (-1) ((a.T t).arms j) := by
  rw [a.done.past _ h] at v w ⊢
  change j ∈ support (a.X t).packet false at v
  change j ∉ support (a.X t).packet true at w
  change solid e.s (-1) (Crossing.lookup (a.X t).packet ((a.X t).arm e.E) j)
  have y := a.active h
  obtain ⟨i,z,_,rfl⟩ := Bundle.mem_pool.mp v
  let k : Fin (a.X t).data.n := ⟨i,z.trans_eq y.stores.len⟩
  have f : Bundle.black (a.X t).packet i ≠ true :=
    fun g => w (Bundle.mem_pool.mpr ⟨i,z,Or.inr g,rfl⟩)
  have b : (a.X t).data.tint k = -1 := by
    rw [y.stores.color]
    change TF.tone (Bundle.black (a.X t).packet i) = _
    rw [Bool.eq_false_of_not_eq_true f]
    rfl
  change solid e.s (-1) (Crossing.lookup (a.X t).packet ((a.X t).arm e.E)
    (Bundle.name (a.X t).packet k.val))
  rw [Crossing.lookup_at y.stores,← b]
  exact Flood.under_color e.env.walk e.p y.under k

theorem white (h : t ≤ e.len q) {v : Fin N → F} (b : cabinet a.T t false j v)
    (n : ¬∃ w, cabinet a.T t true j w) : solid e.s (-1) v := by
  have d := (a.done.course.stored (e.nonempty q)).sequence.flags false
  obtain ⟨z,rfl⟩ := b
  obtain ⟨i,w,_⟩ := d.final_at h z
  have v : i ≤ t ∧ j ∈ support (a.T i).list false := by
    rcases w with ⟨rfl,y⟩|⟨l,y⟩
    · exact ⟨le_rfl,y⟩
    exact ⟨l.le,y.1⟩
  rw [d.archived h w]
  exact a.pale (v.1.trans h) v.2 (fun k => n ⟨_,Weave.saved_at v.1 k,rfl⟩)

theorem toneAt (h : t ≤ e.len q) {v : Fin N → F} (b : cabinet a.T t true j v) :
    solid e.s 1 v :=
  (a.done.course.stored (e.nonempty q)).sequence.tone h _ _ b
end Receipt

namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)
    (f : ∀ i, Aux.survives x₂ evt i → π (axis F i) = axis F (α i))
    {v₁ : Fin N₂ → F} {i₁ : Fin N₂}

include g f in
theorem carry (a₂ : Receipt e₂ q₂) (r₀ : root e₂.p q₂)
    (r₁ : root e.p q) (p₀ : Ridge.paired e₂.p e.p evt α q₂ q)
    (h : Moor.current e₂.s e₂.uid a₂.T (left e₂ evt q₂) c j v₁) (n : v₁ i₁ ≠ 0) :
    Aux.survives x₂ evt i₁ := by
  have old : Atlas e.δ e.C e₂.A e₂.r e₂.pay e₂.s e₂.V e₂.ξ e₂.σ e₂.τ
      e₂.code e₂.stamp e₂.pick e₂.E e₂.Ψ e₂.alt e₂.R e₂.h e₂.S e₂.L e₂.J e₂.l e₂.clock :=
    by rw [← g.δ,← g.same];exact e₂.env
  have done : Position e.C e₂.A e₂.r e₂.pay e₂.s e₂.V e₂.ξ e₂.code e₂.stamp e₂.pick
      e₂.E e₂.Ψ q₂ a₂.u.crew (e₂.cutoff q₂) a₂.u.z a₂.u.Z a₂.u.tests a₂.u.seed e₂.J e₂.l
      (e₂.len q₂) a₂.T a₂.D a₂.X a₂.H a₂.B a₂.L a₂.w :=
    by rw [← g.same];exact a₂.done
  rw [g.elapsed r₀ r₁ p₀] at h
  exact retained_probes e.env old a₂.u.ready g.kept f (e₂.first q₂)
    a₂.u.skiff done r₁ r₀ p₀ (g.positive r₀ r₁ p₀) h n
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


namespace Dock

theorem submerged {u' : Fin N → F} (h : d₀.describes 0 M)
    (k : pack d₀ c i u') (b : i < Zone.span e.K) : line d₀ c i u' :=
  arm_or_line h k b

def Truth (d : Contour e) : Prop :=
  ∀ i v, pack d false i v → ∀ j, v j ≠ 0 →
    ((j.val < Level.count x) ↔ ∃ w, pack d true i w)
def Kept (d : Contour e) (S : Set (Fin N)) : Prop :=
  ∀ i v, pack d false i v → ∀ j, v j ≠ 0 → j ∈ S

theorem sort (e : Scene F N m x) (i : Fin N) :
    i.val < Level.count x ↔ e.s i = 1 := by
  rw [e.env.dye i,TF.tone]
  simp

end Dock
namespace Change
variable (g : Change e₂ e evt hits α π) (D : Ledger e₂ v₂)
    (f : ∀ i, Aux.survives x₂ evt i → π (axis F i) = axis F (α i))
    {v₁ : Fin N₂ → F} {i₁ j₁ : Fin N₂}
    (b : (D.keep g.old_cache).describes 0 M)
include g

theorem archived (r₀ : root e₂.p q₂) (m : (D.keep g.old_cache).C q₂ c j v₁) :
    0 < Ridge.cut e₂.p evt q₂ ∧
    cabinet (D.book q₂ r₀).T (left e₂ evt q₂) c j v₁ := by
  change D.cells (Ridge.cut e₂.p evt) q₂ c j v₁ at m
  rw [Ledger.cells,dite_eq_left r₀] at m
  split at m
  · exact False.elim m
  next n =>
    refine ⟨?_,m⟩
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,(regular _ _).start] at n
    exact n rfl

theorem owner_row (h : Dock.stay (D.keep g.old_cache) i₁) :
    ∃ q₂, ∃ r₀ : root e₂.p q₂, ∃ q, root e.p q ∧ Ridge.paired e₂.p e.p evt α q₂ q ∧
    i₁ ∈ ((D.book q₂ r₀).T (left e₂ evt q₂)).chart.dom ∧
    (D.keep g.old_cache).physical 0 i₁ = rowsAt (D.book q₂ r₀).T (left e₂ evt q₂) i₁ := by
  obtain ⟨r,h⟩ := h
  obtain ⟨z,y⟩ := Flock.occupied h
  obtain ⟨q,u,v⟩ := g.owner y
  refine ⟨z,y.1.1,q,v.1.1,u,?_,?_⟩
  · rw [g.elapsed y.1.1 v.1.1 u,g.old_area D y.1.1 v.1.1 u];exact y.1.2
  rw [Dock.rows,Flock.owner y]
  change D.W (Ridge.cut e₂.p evt) z i₁ = _
  rw [Ledger.W,dite_eq_left y.1.1]
  rfl

include f in
theorem supported : Dock.Kept (D.keep g.old_cache) {i | Aux.survives x₂ evt i} := by
  rintro i v (⟨q₂,r₀,_,y⟩|⟨j,h,rfl,_,rfl⟩) k m
  · obtain ⟨z,l⟩ := g.archived D r₀ y
    obtain ⟨q,r₁,w⟩ := from_cut e₂.p e.p e₂.env.inc g.kept z
    exact g.carry f (D.book q₂ r₀) r₀ r₁ w (c:=false) (j:=i) (.inr l) m
  obtain ⟨q₂,r₀,q,r₁,w,l,a⟩ := g.owner_row D h
  rw [a] at m
  exact g.carry f (D.book q₂ r₀) r₀ r₁ w (c:=false) (j:=e₂.uid j)
    (.inl ⟨j,l,rfl,Or.inl rfl,rfl⟩) m

theorem tinted (m : Dock.pack (D.keep g.old_cache) true j v₁) :
    solid e₂.s 1 v₁ := by
  rcases m with ⟨q₂,r₀,_,y⟩|⟨i,h,rfl,k,rfl⟩
  · exact (D.book q₂ r₀).toneAt ((regular _ _).mono (g.old_cache.bound q₂) le_rfl)
      (g.archived D r₀ y).2
  obtain ⟨q₂,r₀,q,r₁,w,l,a⟩ := g.owner_row D h
  rw [a,← k.resolve_left (by decide)]
  have e : left e₂ evt q₂ ≤ e₂.len q₂ := (regular _ _).mono (g.old_cache.bound q₂) le_rfl
  exact (((D.book q₂ r₀).done.course.stored (e₂.nonempty q₂)).sequence.atNode e).color i l

include b in
theorem color : Dock.Truth (D.keep g.old_cache) := by
  intro i v h j m
  rw [Dock.sort e₂ j]
  constructor
  · intro y
    rcases h with ⟨q₂,r₀,_,k⟩|⟨z,h,rfl,_,rfl⟩
    · obtain ⟨n,z⟩ := g.archived D r₀ k
      have e : left e₂ evt q₂ ≤ e₂.len q₂ := (regular _ _).mono (g.old_cache.bound q₂) le_rfl
      by_contra! u
      have n₀ : ¬∃ w, cabinet (D.book q₂ r₀).T (left e₂ evt q₂) true i w := by
        rintro ⟨w,l⟩
        have p : left e₂ evt q₂ ≠ 0 := ((D.keep g.old_cache).warm (q:=q₂)).not.mpr n.ne'
        refine u w (.inl ⟨q₂,r₀,trivial,?_⟩)
        change D.cells _ _ true i w
        unfold left at p
        rw [Ledger.cells,dite_eq_left r₀,ite_eq_right p]; exact l
      have e₀ := (D.book q₂ r₀).white e z n₀ j m
      exact (by omega)
    obtain ⟨q₂,r₀,q,r₁,w,l,a⟩ := g.owner_row D h
    have e : left e₂ evt q₂ ≤ e₂.len q₂ := (regular _ _).mono (g.old_cache.bound q₂) le_rfl
    rw [a] at m
    have y' := (((D.book q₂ r₀).done.course.stored (e₂.nonempty q₂)).sequence.atNode e).color z l j m
    exact ⟨_,.inr ⟨z,h,rfl,Or.inr (y'.symm.trans y),rfl⟩⟩
  rintro ⟨w,k⟩
  have l := b.good.valid _ _ _ _ _ (Dock.subset _ _ _ _ h) (Dock.subset _ _ _ _ k)
  exact g.tinted D k j (l ▸ m)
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

namespace Dock
open NR15.Root.DNS
abbrev Data (F : Type) := Ridge.Data F × Mem ℕ
def hit (d : Data F) (i z : ℕ) :=
  d.1.2.2.1 z && decide (0 < d.2 z) &&
    Fold.inHead d.1.1.1 (d.1.2.2.2 z (d.2 z - 1)) i
def side (d : Data F) := d.1.1.1.2.1
def live (u : Data F × ℕ) := decide (0 < (NR53.enumerate (hit u.1 u.2) (side u.1)).1)
def marks (d : Data F) (n : ℕ) := Torch.table (fun v => v.2)
  (fun _ => false) (fun v => live (v.1.1,v.2)) (d,n)

variable {I : Type} {T : I → ℝ}
theorem fast : Quick F (fun u => side u.1) (live (F:=F)) := by
  have b := Quick.unit (fun u : Data F × ℕ => side u.1)
  have k := Fixed.enumerate (show Fixed F (fun u : Data F × ℕ => side u.1) by circuit)
    (show Fixed F (fun u : (Data F × ℕ) × ℕ => hit u.1.1 u.1.2 u.2) by circuit)
    id b (fun _ => le_add_of_nonneg_right zero_le_one)
  exact k.thenFixed (show Fixed F (fun u : Ids => decide (0 < u.1)) by circuit) b

theorem paid_marks {d : I → Data F} {n : I → ℕ} (b : Budget T)
    (u : ∀ i, ((n i * (side (d i)+1):ℕ):ℝ) ≤ T i) :
    Paid F (fun i => (d i,n i)) (fun i => marks (d i) (n i)) T := by
  have q : Quick F (fun x : (Data F × ℕ) × ℕ => side x.1.1)
      (fun x => live (x.1.1,x.2)) := by
    have h := Quick.unit (fun x : (Data F × ℕ) × ℕ => side x.1.1)
    exact ((show Fixed F (fun x : (Data F × ℕ) × ℕ => (x.1.1,x.2)) by circuit).paid id h).seq
      (fast.app h (fun _ => le_add_of_nonneg_right zero_le_one))
  exact Torch.paid_table Fixed.var.snd (by circuit) q b fun i => by
    simpa only [sum_const,card_range,smul_eq_mul] using u i

def select (v : Flock.Labels × Mem Bool) (c : Bool) :=
  NR53.enumerate v.2 (Flock.lands v.1 c)
def castIds (s : Mem ℕ) (x : Ids) : Ids := (x.1,tab 0 x.1 (s ∘ x.2))
def stripe (v : Flock.Labels × Mem Bool) (c : Bool) :=
  castIds v.1.2.2.1 (select v c)
def color (v : Flock.Labels × Mem Bool) : Mix.Shelf := (stripe v false,stripe v true)

variable {vv : Flock.Labels × Mem Bool}
theorem prefix_le : (stripe vv c).1 ≤ Flock.lands vv.1 c := by
  have h (f : Mem Bool) (n : ℕ) : (NR53.enumerate f n).1 ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      change (if f n then NR53.pushId n (NR53.enumerate f n) else NR53.enumerate f n).1 ≤ n+1
      split
      · exact Nat.succ_le_succ ih
      exact Nat.le_succ_of_le ih
  exact h vv.2 _

theorem paid_color {v : I → Flock.Labels × Mem Bool} (b : Budget T)
    (u : ∀ i c, ((Flock.lands (v i).1 c):ℝ) ≤ T i) : Paid F v (color ∘ v) T := by
  have q (c : Bool) : Paid F v (fun i => stripe (v i) c) T := by
    have h : Paid F v (fun i => select (v i) c) T :=
      Fixed.enumerate (show Fixed F (fun v : Flock.Labels × Mem Bool => Flock.lands v.1 c) by circuit)
        (Fixed.var.fst.snd.get Fixed.var.snd) v b (fun i => u i c)
    have a := (Fixed.var.paid (F:=F) v b).fst.snd.snd.fst.pair h
    exact h.fst.pair (a.seq (Fixed.var.snd.fst.payTab (.num 0)
      (show Fixed F (fun u : (Mem ℕ × Ids) × ℕ => u.1.1 (u.1.2.2 u.2)) by circuit) _ b
      (fun i => (Nat.cast_le.mpr prefix_le).trans (u i c))))
  exact (q false).pair (q true)

def group (e : Scene F N m x) (border : Mem ℕ) :=
  (Flock.labels N x e.ξ e.code,marks (index x,border) N)

theorem lit (b : Mem ℕ) (k : ∀ q : Slot x, b q.val = d₀.b q) (i : Fin N) :
    marks (index x,b) N i.val = true ↔ stay d₀ i := by
  rw [marks,Torch.table,tab_in _ _ i.isLt]
  dsimp only [live]
  rw [decide_eq_true_eq]
  have v (q : Slot x) : hit (index x,b) i.val q.val = true ↔ Flock.holds e.p d₀.b i q := by
    dsimp only [hit]
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,index_root e.p,k]
    by_cases m : d₀.b q = 0
    · simp [m,Flock.holds]
    have y : d₀.b q - 1 ≤ Ridge.pos e.p q := by have := d₀.cache.bound q;omega
    rw [Ridge.read y,show (index x).1.1 = Fold.book x from rfl,Fold.head_iff (p:=e.p),Flock.holds,Flock.footprint,ite_eq_right m]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Nat.pos_of_ne_zero m⟩,h.2⟩⟩
  have y := enumerate_spec (hit (index x,b) i.val) (side (index x,b))
  constructor
  · intro h
    obtain ⟨u,j⟩ := y.valid 0 h
    exact ⟨⟨_,u⟩,(v _).mp j⟩
  rintro ⟨q,z⟩
  obtain ⟨i,u,_⟩ := y.all q.val q.isLt ((v q).mpr z)
  exact (Nat.zero_le _).trans_lt u
end Dock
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

namespace Dock
open Ramp.Rack
variable {border : Mem ℕ} (u₁ : ∀ q : Slot x, border q.val = d₀.b q)
  (h : d₀.describes 0 M)

theorem stripes (b : Flock.Labels × Mem Bool) (c : Bool) : Mix.get (color b) c = stripe b c := by
  cases c <;> rfl

include u₁ in
theorem marks_rows : Mix.Records (color (group e border)) (line d₀) := by
  intro c j
  let f := (group e border).2
  let n := Flock.lands (Flock.labels N x e.ξ e.code) c
  have s := NR53.enumerate_spec f n
  have l : n ≤ N := by cases c;exact le_rfl;exact min_le_left _ _
  rw [Mix.member,stripes]
  constructor
  · intro m
    obtain ⟨i,b,rfl⟩ := mem_image.mp m
    have w : i < (select (group e border) c).1 := mem_range.mp b
    obtain ⟨r,a⟩ := s.valid _ w
    let z : Fin N := ⟨_,r.trans_le l⟩
    have y : (stripe (group e border) c).2 i = e.uid z := tab_in _ _ w
    exact ⟨_,z,(lit border u₁ z).mp a,y.symm,(Flock.available (ξ:=e.ξ) (code:=e.code) e.fit.dye z c).mpr r,rfl⟩
  rintro ⟨_,z,a,rfl,b,_⟩
  have w := (Flock.available (ξ:=e.ξ) (code:=e.code) e.fit.dye z c).mp b
  obtain ⟨i,h,t⟩ := s.all _ w ((lit border u₁ z).mpr a)
  exact mem_image.mpr ⟨i,mem_range.mpr h,(tab_in _ _ h).trans (congrArg e.ξ t)⟩

def manifest (v : (Flock.Labels × Mem Bool) × Span) := Mix.union (unionAt v.2) (color v.1)
def shipment (e : Scene F N m x) (border : Mem ℕ) (M : ListAt) :=
  (group e border,M,0,extentCount x)

theorem cost (h : d₀.describes 0 M) (border : Mem ℕ) (c : Bool) :
    (Mix.get (manifest (shipment e border M)) c).1 ≤ e.S*Cloth.width e.K e.R c := by
  have y := Flock.Trunk.tally h e.fit c
  apply (Ramp.Pocket.joined ..).trans
  rw [Ramp.Rack.get_eq,stripes]
  have p := Mix.combine_le (batch (M,0,extentCount x) c)
  have w : Flock.lands (group e border).1 c ≤ Cloth.width e.K e.R c := by
    cases c
    · exact e.fit.dim
    exact (min_le_right _ _).trans e.fit.size
  have l := (prefix_le (vv:=group e border)).trans w
  exact (Nat.add_le_add p l).trans ((Nat.add_le_add_left
    (Nat.le_mul_of_pos_left _ (show 0 < 4 by decide)) _).trans y)

theorem catalog (k : ∀ q : Slot x, border q.val = d₀.b q) (h : d₀.describes 0 M) :
    Mix.Records (manifest (shipment e border M)) (pack d₀) := by
  have m := Flock.Trunk.records h
  rw [columns] at m
  exact m.union (marks_rows k)

variable {I : Type} {T : I → ℝ}
theorem paid_manifest {v : I → (Flock.Labels × Mem Bool) × Span} (b : Budget T)
    (f : ∀ i c, ((Mix.tally (batch (v i).2 c)):ℝ) ≤ T i)
    (g : ∀ i c, ((Flock.lands (v i).1.1 c:ℕ):ℝ) ≤ T i) :
    Paid F v (manifest ∘ v) T := by
  have a := Fixed.var.paid (F:=F) v b
  have z := a.snd.seq (Ramp.Rack.paid (F:=F) (w:=fun i => (v i).2) b f)
  have y := a.fst.seq (paid_color b g)
  refine (z.pair y).seq (Mix.union_paid b (s₁:=fun i => unionAt (v i).2)
    (s₂:=fun i => color (v i).1) ?_ ?_)
  · intro i c
    rw [get_eq]
    exact (Nat.cast_le.mpr (Mix.combine_le _)).trans (f i c)
  intro i c
  rw [stripes]
  exact (Nat.cast_le.mpr prefix_le).trans (g i c)
end Dock
end NR15.Flag.Aux.Vessel.Win
