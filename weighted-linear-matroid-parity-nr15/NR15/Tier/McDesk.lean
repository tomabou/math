import NR15.Tier.MaPrefix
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
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}
variable {u : Supply F} {l : ℤ} {t p : ℕ} {a : Fin n}
  {h : Plan n u} {base : Rescan.Period.Partition n}


/-- A forest of disjoint saved blocks, with one common postorder archive,
prices, leaf owners and cross-block matrix. -/
structure Rooted (n : ℕ) (u : Supply F) (c : Upper (Fin n)) (root ρ : Fin n → Fin n)
    (π f : Fin n → ℤ) (s : Fin n → Bool) (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  width : u.1.1 = n
  length : u.1.2.1 = c.nodes
  upper : ∃ r, Upper.Routed (orderTag n u.1.2) (recall root u.1.2 s u.2.2.2.2)
    r 0 c ρ π f (signs s) P A₀
  bits : color u = s
  prices : payline u 0 = π
  pin : ∀ i, mark u 0 i = (root i).val
  outside : Outside c.zone s root
  labels : Refill.Labels root ρ c
  fits : c.FitsLeaves π (signs s)

/-- The interval allocated to an individual cut. It can have an arbitrary
positive price and an arbitrary initial offset. -/
structure Fragment (n : ℕ) (u : Supply F) (root : Fin n → Fin n)
    (c : Upper (Fin n)) (a : Fin n) (σ f : Fin n → ℤ)
    (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)) : Prop where
  odd : ∀ i, σ i % 2 = 1
  reaches : ∃ (t : ℕ) (l : ℤ) (r : Bool) (ρ : Fin n → Fin n) (π : Fin n → ℤ),
    Upper.Routed (orderTag n u.1.2) (recall root u.1.2 (color u) u.2.2.2.2)
      r t (.rise l c) ρ π (stretch f a l) σ P A₀ ∧
    Refill.Labels root ρ c ∧ c.FitsLeaves π σ ∧ Matches u 0 c.zone π σ ∧
    pivot u (t+c.nodes) = a.val ∧
    (∀ k < t, ∀ i ∈ c.zone, ¬ (orderTag n u.1.2).zone k i) ∧
    (∀ k, t+c.nodes < k → k < u.1.2.1 → ∀ i ∈ c.zone,
      ¬ (orderTag n u.1.2).zone k i)

structure ReadyLog (n : ℕ) (u : Supply F) (root : Fin n → Fin n) : Prop where
  plan : Plan n u
  next : ∀ t < u.1.2.1, ∃ step : Rescan.Period.Partition n, Layout u t step
  start : ∃ base : Rescan.Period.Partition n, base.pin = root ∧ Layout u 0 base
  live : ∃ L : Set (Fin n), (orderTag n u.1.2).Span 0 u.1.2.1 L

theorem Rooted.prepared [NeZero n] (d : Rooted n u c root ρ π f s P A₀) :
    ReadyLog n u root := by
  have y := d.bits
  subst s
  obtain ⟨r,k⟩ := d.upper
  obtain ⟨base,e,sl,g⟩ := d.outside.partition k.kept.taped.built d.labels d.fits
    (fun _ _ => rfl)
  subst root
  have sp : (orderTag n u.1.2).Span 0 u.1.2.1 c.zone := by
    simpa only [d.length,Nat.zero_add] using k.kept.taped.span
  have z := plan d.width (fun i => lt_of_eq_of_lt (d.pin i) (base.pin i).isLt) sp
  have w : Layout u 0 base := ⟨d.pin,sl⟩
  refine ⟨z,?_,⟨base,rfl,w⟩,⟨c.zone,sp⟩⟩
  intro t y
  exact Flow.upper_prefix (h:=z) w k g d.fits w Away.refl
    (fun i _ => ⟨congrFun d.prices i,rfl⟩) (fun i => by unfold signs;split <;> decide)
    (Nat.zero_le t) (by rwa [Nat.zero_add,← d.length])

theorem ReadyLog.away (q : ReadyLog n u root) (b : t ≤ p) (k : p ≤ u.1.2.1)
    {L : Set (Fin n)}
    (s : ∀ i, t ≤ i → i < p → ∀ a ∈ L, ¬ (orderTag n u.1.2).zone i a) :
    Away u t p L := by
  obtain ⟨_,l⟩ := q.live
  refine ⟨b,fun i ti u₀ a v => ⟨s _ ti u₀ _ v,?_⟩⟩
  obtain ⟨j,y,m⟩ := l.active i (Nat.zero_le _) (u₀.trans_le k)
  intro e
  have ja : j = a := Fin.ext (y.symm.trans e)
  subst j
  exact s _ ti u₀ _ v m

end NR53.Recovery.Mid.Fir

