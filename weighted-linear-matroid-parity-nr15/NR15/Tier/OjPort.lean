import NR15.Tier.OiMemo
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open Recovery.Book Recovery.Book.Double
open Packing.Routes

variable {q : Schedule n u k} {β : Recovery.Book F} {Y : Fin u.1.2.1 → Mem Selector}

variable {L D : Set (Fin n)} {Q R : Tagged F (Fin n) (Fin n)}
  {Θ : Fin n → Tagged F (Fin n) (Fin n)} {d : Option (Fin u.1.2.1)}
  {d₀ : Fin n → Option (Fin u.1.2.1)} {part : Rescan.Period.Partition n}
  {m : ℕ} {B : Recovery.Book F}

structure Port (q : Schedule n u k) (β : Recovery.Book F)
    (Y : Fin u.1.2.1 → Mem Selector) (t : ℕ)
    (part : Rescan.Period.Partition n) (L : Set (Fin n)) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (Θ : Fin n → Tagged F (Fin n) (Fin n)) (d : Fin n → Option (Fin u.1.2.1)) : Prop
    extends Context q.h t part L P A₀ Θ d where
  strong : ∀ i ∈ part.active L, Strong q β Y t i.val (cell u t i.val) (Θ i.val) (d i.val)

namespace Schedule
def references (q : Schedule n u k) (w : Fin u.1.2.1)
    (part : Rescan.Period.Partition n) (d₀ : Fin n → Option (Fin u.1.2.1))
    (j : part.Tops) := (d₀ j.val).map (fun x => some (q.link w x))
end Schedule

namespace Port
variable (c : Port q β Y w.val part L P A₀ Θ d₀)
include c

theorem previous (m : Fold u w.val L a)
    (e : w.val = x.val+1) (v : q.band x = q.band w) :
    (part.name a).val = a ∧ part.name a ∈ part.active L ∧
    d₀ a = some x ∧ (field n u x : Set (Fin n)) = cell u w.val a := by
  obtain ⟨i,u₀,r⟩ := q.pivot_in x
  have z : i = a := Fin.ext (r.symm.trans ((q.held _ _ v).trans m.pin))
  subst i
  have p : mark u w.val a = a.val := (q.previous_mark e v u₀).trans m.pin
  have d : (part.name a).val = a := Fin.ext ((c.layout.labels _).symm.trans p)
  have y : part.name a ∈ part.active L := (c.whole.fiber c.layout a).mpr m.live
  have t := c.strong (part.name a) y
  rw [d] at t
  have j := t.prior_hit u₀ e p
  exact ⟨d,y,j,(t.past x j).2⟩

theorem exact_before (m : Fold u w.val L a) : q.ExactBefore w := by
  intro x e v i y
  rw [m.pin] at y
  rw [←Finset.mem_coe,(c.previous m e v).2.2.2]
  exact y

theorem reference (j : part.Tops) (e : j ∈ part.active L) (z : Option (Fin (2*k)))
    (b : q.references w part d₀ j = some z) :
    ∃ x : Fin u.1.2.1, z = some (q.link w x) ∧ x < w ∧
      (field n u x : Set (Fin n)) = cell u w.val j.val := by
  obtain ⟨x,v,r⟩ := Option.map_eq_some_iff.mp b
  exact ⟨x,r.symm,(c.clerk j e).past _ v⟩

theorem links [NeZero n] (m : Fold u w.val L a) :
    Packing.FamilyLinks (part.active L) (q.side w) (q.references w part d₀) := by
  refine ⟨fun _ => Bonds.alive q.lined,?_,?_⟩
  · intro j e z d
    obtain ⟨x,rfl,r,v⟩ := c.reference j e z d
    apply Bonds.strictly (B:=q.fields) (q.is_earlier r)
    have s : field n u x ⊆ field n u w := by
      intro k g
      exact in_field.mpr ((m.area k).mpr (c.whole.contained (c.layout.leader _ e)
        (by rw [←v];exact g)))
    exact disjSum_mono (q.before_link r s) (q.before_link r s)
  · intro j e k s d y z b a₀
    obtain ⟨i,rfl,_,v⟩ := c.reference j e y b
    obtain ⟨l,rfl,_,f⟩ := c.reference k s z a₀
    apply Bonds.apart q.lined
    apply q.linked_apart
    rw [←Finset.disjoint_coe,v,f]
    exact Context.disjoint _ _ d

variable {C : Mem Card} {l : Mem Pointer} {v : Fin n → F} {b₀ : Mem F}

theorem arch (m : Fold u w.val L a) (d : Snapshot q w C l b₀) :
    Packing.Archive (ports part f A) (part.active L) (payline u w.val) (color u) C := by
  exact ⟨fun i => (d.owner i).trans (c.layout.labels i),
    fun i => by rw [d.used,m.area];exact (c.layout.inside c.whole i).symm,
    d.lit,d.price,c.layout.thin,Subtype.val_injective⟩

set_option maxHeartbeats 800000 in
theorem approved [NeZero n] {l₀ : ℤ} (g : Rising u w.val L P a root f σ v A l₀)
    (d : Snapshot q w C l b₀) :
    Packing.Scan (ports part f A) (part.active L) a (payline u w.val) (voice u)
      (fun i : part.Tops => Θ i.val) (atPrice f a v)
      (q.side w) (q.references w part d₀) (chief u w.val) C u.2.2.2.2 b₀ := by
  obtain ⟨r,e⟩ := q.matching (f:=f) (A:=A) g.fold c.layout c.whole (c.exact_before g.fold)
  have x := c.toContext.scan g
  refine ⟨x.clean,x.zero,x.small,x.star,x.prices,c.links g.fold,
    color u,r,c.arch g.fold d,e,fun _ => rfl,
    recorded g.legal g.off (fun _ y => (g.aligned _ y).2),
    Context.col_color g.fold g.aligned g.allow g.small,?_,c.toContext.contact g.old g.valid.le g.same g.aligned⟩
  intro i y
  have z := (c.layout.inside c.whole i).mp y
  rw [d.col _ (in_field.mpr ((g.fold.area i).mpr z))]
  exact Context.col_read q.h g.fold g.valid g.aligned g.row _ z

end Port
end Fast
end NR53.Recovery.Mid.Fir
