import GMP.Near.Cascade.Range

/-!
# Predecessor counts

A catalog may contain equal keys. The count includes every equal
key. A retained interval is open after this prefix precisely when
it contains the requested inorder coordinate.
-/

namespace GMP.Near.Cascade

open GMP.Cluster GMP.Cluster.Inorder GMP.Near.Radix GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route
open GMP.Reduction.ArrayCode

def MonotoneKeys (f : ℕ → ℕ) (n : ℕ) :=
  ∀ ⦃i j⦄, i ≤ j → j < n → f i ≤ f j

structure Prefix (f : ℕ → ℕ) (n q p : ℕ) : Prop where
  length : p ≤ n
  iff : ∀ i < n, i < p ↔ f i ≤ q

abbrev Query (x : Frame) (d : Atlas) (r q p : ℕ) := Prefix (Cascade.key x d r) (length d r) q p

variable {x : Frame} {R K r u v i j e q p : ℕ} {d : Atlas}

theorem Ordered.monotone (a : Ordered x R K d) (hr : r < R) :
    MonotoneKeys (Cascade.key x d r) (length d r) :=
  fun _ _ le hj => a.sorted hr le hj

theorem Ordered.boundary (a : Ordered x R K d) (_hr : r < R) (he : e < events x.a #[])
    (left : start d r ≤ position d.1 e) (right : position d.1 e < stop d r)
    (t : Query x d r q p) :
    position d.1 e < start d r+p ↔ coordinate x e ≤ q := by
  have index : position d.1 e-start d r < length d r := by unfold length; omega
  have iff := t.iff _ index
  have yes : event d r (position d.1 e-start d r) = e := by
    rw [event,Nat.add_sub_of_le left,a.sweep.sorted.get_pos he]
  rw [Cascade.key,yes] at iff
  omega

theorem Ordered.open_iff (a : Ordered x R K d) (hr : r < R)
    (t : Query x d r q p) (live : Live x.a u) (same : owner x.a u = r) :
    Open x.a d.1 (start d r+p) u ↔ Zone x.s (x.id u) q := by
  obtain ⟨l,r⟩ := a.owner_bounds hr live same
  have lt := a.sweep.increasing live
  have enterPos := a.boundary hr (enter_lt live _) l (lt.trans r) t
  have leavePos := a.boundary hr (leave_lt live _) (l.trans lt.le) r t
  have even : enter u%2 = 0 := by unfold enter; omega
  have odd : leave u%2 ≠ 0 := by unfold leave; omega
  simp only [coordinate,even,ite_true,location_enter,location_leave,ite_eq_right odd]
    at enterPos leavePos
  obtain ⟨lo,hi,_⟩ := a.link.reg.tree.range _ (a.link.reg.valid live).2
  change 1 ≤ (node x.s (x.id u)).first at lo
  change (node x.s (x.id u)).first < (node x.s (x.id u)).past at hi
  unfold Open Zone
  exact ⟨fun z => by omega,fun z => ⟨live,by omega,by omega⟩⟩

theorem Ordered.root_open (a : Ordered x R K d) (hr : r < R)
    (t : Query x d r q p) (hq : Valid K q) :
    Open x.a d.1 (start d r+p) (r+1) := by
  have root := a.link.reg.root _ hr
  apply (a.open_iff hr t (a.link.reg.root_live hr) (congrArg Prod.fst root)).mpr
  rw [Frame.id,idAt,root]
  exact Zone.root a.link.reg.tree.toLayout hq

theorem Ordered.open_exact (a : Ordered x R K d) (hr : r < R)
    (t : Query x d r q p) (hq : Valid K q) (u : ℕ) :
    Open x.a d.1 (start d r+p) u ↔ Encloses x.s x.a r q u := by
  constructor
  · intro yes
    have root := a.root_open hr t hq
    have same : owner x.a u = r := by
      have eq : owner x.a (r+1) = r := congrArg Prod.fst (a.link.reg.root _ hr)
      rcases lt_trichotomy (owner x.a u) r with l|mid|g
      · have before := a.sweep.disjoint yes.1 root.1 (.inl (l.trans_eq eq.symm))
        exact (before.not_ge (root.2.1.le.trans yes.2.2)).elim
      · exact mid
      have after := a.sweep.disjoint root.1 yes.1 (.inl (eq.trans_lt g))
      exact (after.not_ge (yes.2.1.le.trans root.2.2)).elim
    exact ⟨yes.1,same,(a.open_iff hr t yes.1 same).mp yes⟩
  rintro ⟨live,same,hit⟩
  exact (a.open_iff hr t live same).mpr hit

end GMP.Near.Cascade
