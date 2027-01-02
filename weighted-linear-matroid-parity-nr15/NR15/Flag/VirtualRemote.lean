import NR15.Flag.VirtualPlace
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open NR15.Flag.Lobby NR15.Flag.Glass

def account (μ : Replace.Packet F) (i o : ℕ) :=
  ∑ k ∈ range o, if has μ i k then (μ.2.1.2 k).2.2.2.1.toNat else 0

theorem account_add (μ : Replace.Packet F) (i o : ℕ) :
    account μ i (o+1) =
    account μ i o + if has μ i o then (μ.2.1.2 o).2.2.2.1.toNat else 0 := by
  rw [account,account,sum_range_succ]

theorem account_ge (μ : Replace.Packet F) (i : ℕ) : Monotone (account μ i) :=
  monotone_nat_of_le_succ (fun n => by rw [account_add];omega)

theorem separate (h : (orderTag n μ).Span o k c.zone) (a : i ∉ c.zone)
    (d : o ≤ k) : account μ i.val k = account μ i.val o := by
  induction k, d using Nat.le_induction with
  | base => rfl
  | succ k h₁ ih =>
    have t : has μ i.val k ≠ true := fun e => a (h.inside k h₁ (Nat.lt_succ_self k) i e)
    rw [account_add,ite_eq_right t,add_zero]
    apply ih
    exact ⟨fun _ v g => h.inside _ v (Nat.lt_succ_of_lt g),
      fun _ v g => h.active _ v (Nat.lt_succ_of_lt g),
      fun _ _ v t g => h.nested _ _ v t (Nat.lt_succ_of_lt g)⟩

def Remote (μ : Replace.Packet F) (o r : ℕ) (c : Upper (Fin n)) (q : Fin n → ℕ) :=
  ∀ l α, c.Site l α →
    (∃ i ∈ α.zone, (r:ℤ) < l + (account μ i.val (o+c.nodes) - account μ i.val o : ℕ)) ∧
    ∀ i ∈ α.zone, q i = r - (account μ i.val (o+c.nodes) - account μ i.val o)

theorem Remote.left (h : Remote μ o r (.merge c d) q)
    (m : (orderTag n μ).Span (o+c.nodes) (o+c.nodes+d.nodes) d.zone)
    (a : Disjoint c.zone d.zone) : Remote μ o r c q := by
  intro l α e
  have u (i : Fin n) (w : i ∈ α.zone) :
      account μ i.val (o+(Upper.merge c d).nodes) = account μ i.val (o+c.nodes) := by
    rw [Upper.nodes,← Nat.add_assoc]
    exact separate m (Set.disjoint_left.mp a (c.hidden_subset (e.below w))) (by omega)
  obtain ⟨⟨i,b,y⟩,z⟩ := h l α (.inl e)
  exact ⟨⟨i,b,by rw [← u _ b]; exact y⟩,fun i b => by rw [← u _ b];exact z _ b⟩

theorem Remote.right (h : Remote μ o r (.merge c d) q)
    (m : (orderTag n μ).Span o (o+c.nodes) c.zone)
    (a : Disjoint c.zone d.zone) : Remote μ (o+c.nodes) r d q := by
  intro l α e
  have u (i : Fin n) (w : i ∈ α.zone) :
      account μ i.val (o+c.nodes) = account μ i.val o :=
    separate m (Set.disjoint_right.mp a (d.hidden_subset (e.below w))) (by omega)
  obtain ⟨⟨i,b,y⟩,z⟩ := h l α (.inr e)
  rw [Upper.nodes,← Nat.add_assoc] at y z
  exact ⟨⟨i,b,by rw [u _ b]; exact y⟩,fun i b => by rw [u _ b];exact z _ b⟩

theorem cut_pos (m : Upper.Kept κ.Known b o c ρ π p s Q A)
    (e : c.Site l α) : 0 < l := by
  induction m with
  | real => exact False.elim e
  | cut z => rw [← e.1]; exact z
  | merge _ _ _ h g => exact e.elim h g
  | raise _ _ _ _ _ _ _ _ _ _ _ h => exact h e
  | adjust _ _ _ h => exact h e

theorem Remote.child (h : Remote μ o r (.rise l c) q)
    (v : Upper.Kept (orderTag n μ).Known b o c ρ π p s Q A)
    (m : ∀ i, (orderTag n μ).zone (o+c.nodes) i ↔ i ∈ c.zone)
    (t : ((orderTag n μ).flags (o+c.nodes)).2.2.2.1 = l) :
    Remote μ o (r-l.toNat) c q := by
  intro k α e
  have u (i : Fin n) (w : i ∈ α.zone) :
      account μ i.val (o+(Upper.rise l c).nodes) =
        account μ i.val (o+c.nodes)+l.toNat := by
    have g : has μ i.val (o+c.nodes) = true := (m i).mpr (c.hidden_subset (e.below w))
    change (μ.2.1.2 (o+c.nodes)).2.2.2.1 = l at t
    rw [Upper.nodes,← Nat.add_assoc,account_add,ite_eq_left g,t]
  have a (i : Fin n) : account μ i.val o ≤ account μ i.val (o+c.nodes) :=
    account_ge μ _ (Nat.le_add_right _ _)
  obtain ⟨⟨i,m₀,y⟩,z⟩ := h k α e
  refine ⟨⟨i,m₀,?_⟩,?_⟩
  · rw [u _ m₀] at y
    have := cut_pos v e
    have := a i
    omega
  intro i w
  rw [z i w,u i w]
  have := a i
  omega

theorem Remote.room (h : Remote μ o r c q)
    (m : Upper.Kept (orderTag n μ).Known b o c ρ π p s Q A) : Room q r c := by
  induction m generalizing r with
  | real => trivial
  | @cut o α _ _ _ _ l _ =>
    obtain ⟨⟨i,v,u⟩,t⟩ := h l α ⟨rfl,rfl⟩
    simp [Upper.nodes] at u t
    exact ⟨u,t⟩
  | merge a b d u v =>
    exact ⟨u (h.left b.taped.span d),v (h.right a.taped.span d)⟩
  | raise a _ _ _ _ _ _ _ _ _ k y =>
    exact y (h.child a k.area k.time)
  | adjust _ _ _ y => exact y h

theorem Room.of_margin {R : ℕ}
    (a : Margin c μ R) (e : r ≤ R) (p₀ : μ.1 = c.nodes)
    (m : Upper.Kept (orderTag n μ).Known b 0 c ρ π p s Q A) :
    Room (fun i => r - allowance μ i.val) r c := by
  apply Remote.room _ m
  intro l α h
  obtain ⟨i,v,w⟩ := a l α h
  change (R:ℤ) < l + (account μ i.val μ.1 : ℤ) at w
  change (∃ i ∈ α.zone, _) ∧ ∀ i ∈ α.zone, r-account μ i.val μ.1 = _
  rw [← p₀,Nat.zero_add]
  have z (j : ℕ) : account μ j 0 = 0 := by simp [account]
  simp only [z,Nat.sub_zero]
  exact ⟨⟨i,v,by omega⟩,fun _ _ => trivial⟩

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

