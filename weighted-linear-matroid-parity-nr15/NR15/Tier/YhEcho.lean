import NR15.Tier.YgEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
variable {n k : ℕ} {B Y : Fin k → Finset (Fin n)} {M : Finset (Fin n)}
  {i j : Fin k} {S T : Finset (Fin n)} {x y : Option (Fin k)}
open NR53.Branched
variable {F : Type} [Field F]
variable {u : Supply F} {t p : ℕ} {a b : Fin n}

open Rescan.Period Rescan.Period.Partition Finset Phys Wedge Wedge.Recover
open scoped Classical
variable {L D : Set (Fin n)} {part : Rescan.Period.Partition n}

open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested Book.Double
variable [DecidableEq F] {h : Kit n u} {π σ f : Fin n → ℤ}
variable {A₀ A₁ : (Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))} {P R : FamilyOut F (Fin n)} {Q : (Tagged F (Fin n) (Fin n))}
  {Θ : Fin n → (Tagged F (Fin n) (Fin n))} {d : Option (Fin u.1.2.1)}

open Skew Matrix

variable {A : Form F (Fin n → F)} {v : Fin n → F}
  {d₀ : Fin n → Option (Fin u.1.2.1)}
  {w : Fin u.1.2.1}
variable {l : ℤ} {root : Fin n → Fin n} {hv : v a = 1}

variable {α β : Upper (Fin n)} {ρ : Fin n → Fin n} {r : Bool}
  {base : Rescan.Period.Partition n}

open NR15.Tier.Track
variable {R₀ R₁ R₂ : Set (Fin n) → Prop}
variable {m : ℕ} {a₀ b₀ : Structure (Fin n)}

namespace Guarded
theorem tiny {S : FamilyOut F (Fin n)} (q : River h t α.full f σ S A₀)
    (b : Upper.Build r α ρ π f σ P A₀)
    (e : α.FitsLeaves π σ) (z : a ∈ α.zone)
    (r₀ : Realizes (stretch f a l) σ (installed P f A a v) (stars F a α.zone)) :
    binary (color u) α.zone := by
  intro w
  have p (i) (g : i ∈ α.zone) : σ i = -1 := by
    rw [←(q.aligned _ g).2,voice,signs,ite_eq_right (by rw [w _ g];decide)]
  obtain ⟨k,d,y⟩ := b.other e z
  exact ⟨k,a,fun _ v => only_pair ((b.ordinary e p).column_node p z r₀) d z y v⟩


set_option maxHeartbeats 1650000 in
theorem lift [NeZero n] (u₀ : Guarded R₀ h m t α.full f σ P A₀)
    (start : Layout u 0 base)
    (b : Upper.Build r α ρ π f σ P A₀)
    (e : α.FitsLeaves π σ)
    (y : Matches u 0 α.zone π σ) (o : ∀ i, σ i % 2 = 1)
    (pos : 0 < l) (held : a ∈ α.zone)
    (allow : Allowed f σ a v) (legal : Legal f σ A)
    (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (range : r = true → ∀ i, v i ≠ 0 → f i - f a < 2*l)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch f a m) σ (installed P f A a v) (stars F a α.zone))
    (entry : (orderTag n u.1.2).Known t α.zone π f σ l a v (A₀.trans (liftAt A a v hv)))
    (data : recall base.pin u.1.2 (color u) u.2.2.2.2 t α.zone A)
    (raise₀ : ∀ Δ, R₀ Δ → Echo Δ α.zone π (stretch f a l) σ (A₀.trans (liftAt A a v hv)) → R₁ Δ) :
    Guarded R₁ h m (t+1) (.stretchBy l α.full) (stretch f a l) σ
      (installed P f A a v) (A₀.trans (liftAt A a v hv)) := by
  obtain ⟨S,j,q,s₀,z₀⟩ := u₀.kept
  have j₀ := j.install f A a v
  have m₀ : Fold u t α.zone a := ⟨held,entry.pin,entry.area⟩
  have g : Rising u t α.zone S a base.pin f σ v A l := by
    refine ⟨m₀,entry.valid,q.aligned,entry.time,entry.row,data,?_,?_,
      legal,off,allow,small,o,pos,j₀.realize (all _ pos)⟩
    · intro i d j z g
      exact q.stable _ d _ z (by rw [start.labels,start.labels,g])
    · exact fun _ d _ z eq => cross _ _ (q.together _ d _ z eq)
  have b₀ : Upper.Build r (.rise l α) ρ π (stretch f a l) σ
      (installed P f A a v) (A₀.trans (liftAt A a v hv)) :=
    .raise b pos held allow legal off small range all
  obtain ⟨part,Θ,d,c⟩ := q.packed.context
  have read := c.toContext.supply g (j.valid b.good) hv
  let w : Fin u.1.2.1 := ⟨t,entry.valid⟩
  have past (i : Fin u.1.2.1) (z : some w = some i) :
      i.val < t+1 ∧ (field n u i : Set (Fin n)) = α.zone := by
    obtain rfl := Option.some.inj z
    exact ⟨Nat.lt_succ_self t,Set.ext (fun k => in_field.trans (m₀.area k))⟩
  have service := marked_clerk (α₀:=.rise l α) (q:=h.graph) b₀ j₀ (fun _ v => (y _ v).1)
    (g.prices h.graph.h) (all _ pos) past read
  have old := Port.capture (w:=w) c g (j.valid b.good) hv h.saved service
  have r₀ := narrow (A₀.trans (liftAt A a v hv)) α.zone (installed S f A a v)
  have next := old.shrink r₀ (marked_clerk (α₀:=.rise l α) (q:=h.graph) b₀ j₀.prune
    (fun _ v => (y _ v).1) (g.prices h.graph.h) (all _ pos) past (shrink_clerk r₀ read))
  obtain ⟨part',s⟩ := m₀.layout h.graph.h c.layout c.whole (tiny q b e held (all _ pos))
    (b.other e held)
  have rated := s₀.lift j b (fun _ v => (y _ v).1) u₀.span u₀.lower hv entry
    allow legal o pos (all _ pos)
  refine ⟨u₀.lower.trans (Nat.le_succ _),entry.valid,u₀.span.next held entry,_,j₀.prune,
    ?_,rated,?_⟩
  swap
  ·
    intro Δ w b x y val c
    refine raise₀ _ ?_ (echo (α:=.rise l α) b₀ ⟨j₀.sub val.1,val.2⟩ c)
    obtain ⟨⟨x,y,h₀,rfl,rfl⟩,_⟩ := val
    exact z₀ h₀ c.child
  exact ⟨Parcel.single s (m₀.area_next h.graph.h c.layout c.whole) held next
    (restricted (α:=.rise l α) b₀ j₀.prune),
    g.prices h.graph.h,q.closed,fun _ d _ z _ => (m₀.hit h.graph.h d).trans
      (m₀.hit h.graph.h z).symm,fun _ d _ z _ => ⟨d,z⟩⟩

end Guarded
end NR53.Recovery.Mid.Fir.Fast

