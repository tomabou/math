import NR15.Tier.KgOutside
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

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

structure Station (n : ℕ) (u : Supply F) (live : Mem Bool) (c : Upper (Fin n))
    (root ρ : Fin n → Fin n) (π f : Fin n → ℤ) (s : Fin n → Bool)
    (P : FamilyOut F (Fin n))
    (A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  width : u.1.1 = n
  length : u.1.2.1 = c.nodes
  upper : Upper.Routed (orderTag n u.1.2) (recall root u.1.2 s u.2.2.2.2)
    true 0 c ρ π f (signs s) P A₀
  top : recall root u.1.2 s u.2.2.2.2 u.1.2.1 Set.univ A
  legal : Legal f (signs s) A
  blank : Blank c.full A
  bits : color u = s
  prices : payline u 0 = π
  name : ∃ pin, (∀ i, mark u 0 i = (pin i : Fin n).val) ∧
    (∀ i ∈ c.zone, pin i = root i) ∧ Outside c.zone s pin
  scope : ∀ i ∉ c.zone, root i = i
  labels : Refill.Labels root ρ c
  fits : c.FitsLeaves π (signs s)
  external : ∀ i ∉ c.zone, f i = π i
  mask : ∀ i : Fin n, live i.val = true ↔ i ∈ c.zone

def Suitable (u : Supply F) (live : Mem Bool) (solve : Book.Solver F) (δ : ℝ) (k : ℕ) :=
  ∃ h : Plan u.1.1 u, (stock u live).launch.Allowed solve (9/4+δ) (h.forest none) k

def test (solve : Book.Solver F) (a : Supply F × Mem Bool) :=
  (stock a.1 a.2).launch.answer solve

set_option maxHeartbeats 2200000 in
theorem Station.tested [NeZero n] (w : Station n u live c root ρ π f s P A₀ A)
    (dδ : 0 < δ) (ok : Roof.Solves δ solve k) :
    Suitable u live solve δ k ∧ Verdict c.zone s P A₀ f A (test solve (u,live)) := by
  have de := w.width
  subst n
  have se := w.bits
  subst s
  obtain ⟨pin,val,inside,outside⟩ := w.name
  have b := w.upper.kept.taped.built
  obtain ⟨base,ep,sl,lb⟩ := outside.partition b w.labels w.fits inside
  subst pin
  have sp : (orderTag u.1.1 u.1.2).Span 0 u.1.2.1 c.zone := by
    simpa only [Nat.zero_add,w.length] using w.upper.kept.taped.span
  have h : Plan u.1.1 u := plan rfl (fun i => lt_of_eq_of_lt (val i) (base.pin i).isLt) sp
  have l : Layout u 0 base := ⟨val,sl⟩
  have a := w.upper.map (u₁:=recall base.pin u.1.2 (color u) u.2.2.2.2)
    (fun _ _ _ _ _ p i l m j g y z => p i l m j g y
      (fun e => z (joined_pin w.labels inside w.scope e)))
  have flow : Flow h u.1.2.1 c.full f (voice u) P A₀ := by
    have v := Flow.upper h l a lb w.fits l Away.refl
      (fun i _ => ⟨congrFun w.prices i,rfl⟩) (fun i => by unfold signs;split <;> decide)
    rw [Nat.zero_add,← w.length] at v
    exact v
  have m := Away.of_span (u:=u) (Nat.zero_le _) sp disjoint_compl_right
  obtain ⟨part,Θ,d,cx⟩ := flow.packed.context
  have px := flow.prices_top m (fun i v => (congrFun w.prices i).trans (w.external i v).symm)
  have display : Displays u live c.zone := w.mask
  have j := cx.top_join display px w.legal
  have vw := flow.view m display cx px w.blank w.legal w.top
    (fun i v => (val _).trans (congrArg Fin.val (inside i v))) w.scope
    (fun _ v => w.labels.inside b v)
  obtain ⟨cost,result⟩ := j.assess vw dδ ok
  exact ⟨⟨h,cost⟩,cx.accept m px display
    (fun i a z e => outside.tips i a z (Fin.ext ((val i).symm.trans e))) result⟩

end NR53.Recovery.Mid.Fir

