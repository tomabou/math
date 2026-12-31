import NR53.WideLabAgendaLayoutPay

/-! Transfer two consecutive records iff there is no boundary between them. A monitored active cut forces such a boundary at its first occurrence. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Agenda
open Finset Matrix Skew Branched Columns
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r : ℕ} {V : Type} [Fintype V] [DecidableEq V] {g h : V}
  {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {B : Base V n} {γ : V → Spin.Structure (Fin n)}
  {Γ : V → Spin.Structure (Fin m)} {j₁ : V → Fin m}
  {door base : V → ℕ} {κ ω : Replace.Packet F}
  {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
variable {x : Files} {a : Plan}
open Pack Postorder.Split Contacts.Remap.Runs
local notation "pt" => Postorder.Split.cut
variable {α β : Strip} {d v : Table} {L : Layout}

section

def Monitors (α : Strip) (j₁ : V → Fin m) :=
  ∀ g, ∃ i < α.watch.1, α.watch.2 i = (j₁ g).val

def Fenced (β : Strip) (γ : V → Spin.Structure (Fin n)) (base : V → ℕ) :=
  ∀ g, β.endBit (base g+(γ g).nodes) = true ∧
    (0 < base g+(γ g).nodes → β.endBit (base g+(γ g).nodes-1) = true)

theorem fenced {z : Postorder.Job F} {u : Ids}
    (t : NR53.Names u (fun g => base g+(γ g).nodes))
    (c : ∀ g, base g+(γ g).nodes < z.count) :
    Fenced (Pack.lower z r u w) γ base := by
  intro g
  have p : pinSet u (base g+(γ g).nodes) = true := (pinSet_spec ..).mpr (t.member g)
  constructor
  · change fences z.count _ u _ = _
    simp [fences,c g,p]
  intro h
  have b := c g
  change fences z.count _ u _ = _
  rw [fences,tab_in _ _ (by omega),Nat.sub_add_cancel h,p,Bool.or_true]

theorem post_succ (γ : V → Spin.Structure (Fin n)) (q : ∀ g, door g ≠ k+1) :
    post γ door (k+1) = post γ door k + 1 := by
  rw [post,start_one]
  simp [q]

variable (u₀ : Source x B γ j₁ κ ω base)
include u₀
theorem Source.high_step (f : Pegged α κ) (q : Monitors α j₁)
    (c : k+1 < κ.1) (p : α.boundary k = false) :
    displace x (k+1) = displace x k + 1 := by
  rw [u₀.above c,u₀.above (Nat.lt_of_succ_lt c)]
  apply post_succ
  intro g h
  obtain ⟨i,b,m⟩ := q g
  have v := ((α.inside (by rw [f.count];omega)).mp p).2 (⟨i,b⟩ : Fin α.watch.1)
  simp only [Strip.entry,Strip.mask,m,f.flags] at v
  have w := u₀.first g
  rw [h] at w
  have e : (orderTag _ κ).zone k (j₁ g) := v.trans (w.2.1 c)
  have := w.2.2 k (Nat.lt_of_succ_lt c) e
  omega

theorem Source.low_step (f : Pegged β ω) (q : Fenced β γ base)
    (c : k < ω.1) (p : β.boundary k = false) :
    displace x (κ.1+(k+1)) = displace x (κ.1+k) + 1 := by
  obtain ⟨g,w⟩ := u₀.seen _ c
  obtain ⟨a,b⟩ := ((u₀.ends g).2 _ c).mp w
  have y := ((β.inside (by rwa [f.count])).mp p).1
  have h : k < base g+(γ g).nodes :=
    lt_of_le_of_ne b fun e => Bool.false_ne_true (y.symm.trans (e.symm ▸ (q g).1))
  rw [u₀.below (mem_packet.mpr (And.intro (Nat.le_succ_of_le a) h)),
    u₀.below (mem_packet.mpr (And.intro a b))]
  omega

end

/-! A routed pair of strips preserves adjacency inside each old interval. An endpoint tag is copied at the inverse address. -/
def priorBit (α β : Strip) (k : ℕ) :=
  if k < α.count then α.boundary k else β.boundary (k - α.count)
def edgeBit (L : Layout) (α β : Strip) :=
  tab false L.total fun k => priorBit α β (L.origin k)
def combined (L : Layout) (α β : Strip) := parts L.total (edgeBit L α β)

structure Routing (L : Layout) (α β : Strip) : Prop where
  count : L.1 = (α.count,β.count)
  toAt : ∀ k < L.total, L.dest k < L.total ∧ L.origin (L.dest k) = k
  fromAt : ∀ k < L.total, L.origin k < L.total ∧ L.dest (L.origin k) = k
  next : ∀ k < L.total, priorBit α β k = false → k+1 < L.total ∧ L.dest (k+1) = L.dest k+1

theorem boundary_last (f : Strata α n r) : Stops α.count α.boundary := by
  intro k a
  rw [Strip.boundary,tab_in _ _ (show k < α.count by omega),Strip.finish,f.last k a,
    Bool.true_or]

theorem Source.routing (v : Source x B γ j₁ κ ω base)
    (u : Strata α m r) (w : Strata β n p)
    (f : Pegged α κ) (e : Pegged β ω)
    (q : Monitors α j₁) (z : Fenced β γ base) : Routing (layout x) α β := by
  refine ⟨by rw [v.sizes,f.count,e.count],?_,?_,?_⟩
  · intro k h
    change k < x.total at h
    rw [dest_at h]
    exact ⟨v.bound h,v.origin_at h⟩
  · intro k h
    obtain ⟨b,t⟩ := v.inverse h
    rw [dest_at b,t]
    exact ⟨b,rfl⟩
  intro k h t
  change k < x.total at h
  have a₀ := v.total
  have g := f.count
  have m := e.count
  rw [priorBit] at t
  split at t
  next b =>
    have y : k+1 < α.count := lt_of_le_of_ne b (fun r =>
      Bool.false_ne_true (t.symm.trans (boundary_last u k r)))
    have a : k+1 < x.total := by omega
    rw [dest_at a,dest_at h]
    exact ⟨a,v.high_step f q (by omega) t⟩
  next b =>
    have y : k-α.count+1 < β.count := lt_of_le_of_ne (by omega) (fun r =>
      Bool.false_ne_true (t.symm.trans (boundary_last w _ r)))
    have a : k+1 < x.total := by omega
    have s := v.low_step e z (by omega) t
    rw [← Nat.add_assoc,show κ.1 + (k-α.count) = k by omega] at s
    rw [dest_at a,dest_at h]
    exact ⟨a,s⟩

theorem Routing.length (v : Routing L α β) : L.total = α.count + β.count := by
  rw [Layout.total,v.count]

theorem Routing.stops (v : Routing L α β) : Stops L.total (edgeBit L α β) := by
  intro k a
  have h : k < L.total := by omega
  rw [edgeBit,tab_in _ _ h]
  apply Bool.eq_true_of_not_eq_false
  intro t
  obtain ⟨b,f⟩ := v.fromAt k h
  obtain ⟨q,u⟩ := v.next _ b t
  exact (v.toAt _ q).1.ne ((u.trans (congrArg (·+1) f)).trans a)

theorem Routing.edge (v : Routing L α β) (h : k < L.total) :
    edgeBit L α β (L.dest k) = priorBit α β k := by
  obtain ⟨a,b⟩ := v.toAt k h
  rw [edgeBit,tab_in _ _ a,b]

end NR53.Wedge.Spin.Deferred.Ledger.Agenda
