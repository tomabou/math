import NR53.DunlinAtlasDictionary
import NR53.LapwingMidSupport
import NR53.DunlinSeenPrice

/-! Intermediate times need valid prices only on real pairs. A live singleton may now have odd physical price. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open Matrix Finset Module Skew Crop NR53.Branched Wedge.Recover
open scoped Classical symmDiff
variable {F V : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V]
  {n m t r p h : ℕ} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m}
  {S T : Selection r} {J K J₀ J₁ : Selection p}
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) m}
  {τ' : Reprice.Task (Ordinary.Name p T) t}
  {D D' : V → Act F n} {c : Upper (Fin m)} {c' : Upper (Fin t)}
  {root ρ φ : Fin m → Fin m} {π χ q q' : Fin m → ℤ}
  {Q Q' : FamilyOut F (Fin m)} {β : Spin.Structure (Fin m)}
  {B₀ B₁ E : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M N H : Form F (Fin m → F)}
  {Z W : List (Fin m)} {y : Ext F (Fin m → F)} {a b : ℤ}
  {G : Ext F (Fin t → F) ≃ₗ[F] Ext F (Fin t → F)}
variable {o : Atlas F V n r p}
open Skew.Hubs Front Phys NR53.Branched.Rescan.Period Recovery.Extract
variable {I G₀ : Type} [Fintype I] {W₀ : Family F (Fin m) I}
  {R : Hubs W₀ G₀} {x : Cabinet F} {P : G₀ → FamilyOut F (Fin m)}
  {g₀ : Fin m → Prop}

structure Atlas.Instant (o : Atlas F V n r p) (A : Mat F r p) (w : Fin p → ℤ)
    (J : Selection p)
    (τ : Reprice.Task (Ordinary.Name p S) m) (e : Fin m ↪ Fin n)
    (D : V → Act F n) (c : Upper (Fin m)) (root ρ : Fin m → Fin m)
    (π q χ : Fin m → ℤ) (Q : FamilyOut F (Fin m))
    (B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))
    (M : Form F (Fin m → F)) : Prop where
  leg : ∀ i, e ((Branched.layout τ).leg i) = (Branched.layout o.task).leg i
  path : Lineage o.base D
  synced : Synced e o.base D c ρ π χ
  names : UpperFile.Wave.Named τ c root
  labels : Refill.Labels root ρ c
  build : ∃ u, Upper.Build u c ρ π q χ Q B₀
  odd : ∀ i, χ i % 2 = 1
  uniform : c.uniform χ
  legal : Legal q χ M
  rates : Restart.PairRates (Branched.layout τ) J w (blend e c o.costs π)
  real : ∀ E, Tracks e (chain o.base o.lower D o.order) E →
    Branched.Represents A J S (Branched.layout τ) (row M B₀ E)

set_option maxHeartbeats 950000 in
theorem Atlas.Instant.dictionary (u : o.Instant A w J τ e D c root ρ π q χ Q B₀ M) :
    ∃ E, ∃ Γ : V → Spin.Structure (Fin m), ∃ β, Tracks e (chain o.base o.lower D o.order) E ∧ Filled Γ c β univ ∧
      β.Pairs (Restart.eitherWay τ) ∧ β.uniform (blend e c o.base.side χ) ∧
      Ready β c.hidden (blend e c o.costs π) (blend e c o.base.side χ) q χ
        (o.offset D) (∑ g, weights o.base D g) Q (E.trans B₀) := by
  obtain ⟨_,b⟩ := u.build
  obtain ⟨j,d,Γ,R,z⟩ := o.data.current u.path u.synced
  obtain ⟨β,h,v⟩ := z.surface u.synced b u.odd o.nodup o.total
  have m := h.oriented b.separate u.uniform (fun g => (z.shape g).uniform (o.colors g))
    (u.synced.hinged b o.data.odd u.odd o.costs)
  have a := h.aligned b.separate u.labels u.names
    (fun g _ => old_order (o.fibres g) (z.shape g) u.leg)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,r,_⟩ := v.semantics.complete
    (blend_odd o.data.odd u.odd e c) h.off m u.legal
  exact ⟨_,Γ,β,z.tracked o.order,h,both_pairs a r.build,m,v.semantics⟩

/-! Every zero-grade pivot at this time extends to a completed basis at the corresponding exchange cost. -/
theorem Atlas.Instant.supported
    (u : o.Instant A w J τ e D c root ρ π q χ Q B₀ M)
    (ref : 2 * cost w K = 2 * cost w J + o.offset D)
    (par : Parallel Q (Join P (others R g₀))) (v : matrixForm W₀.form = M) :
    Restart.SupportedAt τ P R g₀ q A w K := by
  obtain ⟨E,Γ,β,t,d,g,a,s⟩ := u.dictionary
  intro T sub h
  rw [v] at h
  have z := (Restart.exact_cost_root u.legal s.valid par).mpr h
  obtain ⟨J',b,f⟩ := Restart.paid_value g (d.zone.symm.trans u.names.zone) s
    (blend_odd o.data.odd u.odd e c) d.off a u.legal u.rates (u.real E t) sub z
  exact ⟨J',b,by omega⟩

end NR53.Wedge.Spin.Deferred.Ledger
