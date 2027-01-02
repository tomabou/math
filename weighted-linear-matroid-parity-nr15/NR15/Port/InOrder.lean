import NR15.Port.Own
import NR15.Root.MdBroad
import NR53.LeafOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Port


open NR53 NR53.Branched NR53.Branched.UpperFile NR53.Branched.Refill
open NR53.Phys NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR15.Root.Solo NR15.Root.Pivot NR15.Root.Mid NR53.Phase
open NR15.Tier.Study (span radius)
open NR15.Digit NR15.Flag Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {x : Digit.Frame F} {X : t.Snapshot} {n p h m d j k b N H : ℕ}

open NR53.Branched.Restart NR53.Postorder NR53.Branched.Reduce.Peel
variable {S : Selection m} {J : Selection p} {w : Fin p → ℤ} {L : Prices m h}
  {e : Reprice.Task (Ordinary.Name p S) n} {i : Fin n} {z : Depot F}
  {y : Tableau F} {v : Addr} {l : Ordinary.Answer} {M : Mat F m p}
  {α β : Spin.Structure (Fin n)} {c : Upper (Fin n)}
  {A B : Form F (Fin n → F)} {s : Fin n → Bool} {π τ χ : Fin n → ℤ}
  {r ρ : Fin n → Fin n} {κ μ : Replace.Packet F}
  {P Q : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C : Matrix (Fin n) (Fin n) F}
  {Y : Restart.Labels} {bits : Mem Bool}

theorem unordered {o : Bool} (u : Aligned (layout e) α)
    (d : Spin.Built o α π τ χ P A₀) :
    α.Pairs (fun j i => realPair e j i ∨ realPair e i j) := by
  apply Spin.Structure.pairs_of_closed _ (layout e).order u.closed _ d
  intro i h k _ ne a
  rw [u.zone] at h
  obtain ⟨⟨j,b⟩,rfl⟩ := h
  have z := (a {j}).mp ((layout e).real.mpr ⟨j,mem_singleton_self j,b,rfl⟩)
  obtain ⟨c,g,t',rfl⟩ := (layout e).real.mp z
  have y := mem_singleton.mp g
  subst c
  cases b <;> cases t'
  · exact (ne rfl).elim
  · exact .inr ⟨j,rfl,rfl⟩
  · exact .inl ⟨j,rfl,rfl⟩
  · exact (ne rfl).elim

/-- Orient both ends according to the permanent names in the price record.
The order of all nontrivial nodes and the induced form stay unchanged. -/
structure InOrder (e : Reprice.Task (Ordinary.Name p S) n) (y : Tableau F)
    (τ : Fin n → ℤ) (κ : Replace.Packet F) (α : Spin.Structure (Fin n))
    (P : FamilyOut F (Fin n)) (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (A : Form F (Fin n → F)) : Prop where
  zone : α.zone = realm e
  pairs : α.Pairs (realPair e)
  side : α.uniform (shades n y)
  out : ∀ i ∉ α.zone, τ i = y.2 i.val
  length : κ.1 = α.nodes
  tape : Spin.Kept (orderTag n κ).Known false 0 α (leafFees n y) τ (shades n y) P A₀
  legal : Legal τ (shades n y) A
  blank : Blank α A
  reads : Spin.physical (forestForm A A₀) = readable n y

theorem in_order (u : Archived (layout e) α τ y false κ)
    (h : Twin (layout e) (shades n y)) :
    ∃ β P A₀ A, InOrder e y τ κ β P A₀ A := by
  obtain ⟨P,A₀,A,t₀,d,b₀,v⟩ := u.stored
  have a := unordered u.sites t₀.taped.built
  have k := (t₀.routes u.length (H:=A) b₀).1
  obtain ⟨β,Q,z₀,l₀,o,_⟩ := k.orient a (sign_odd _)
  refine ⟨β,Q,A₀,A,z₀.zone.trans u.sites.zone,l₀,uniforms l₀ h,?_,
    u.length.trans z₀.nodes.symm,o.kept,d,z₀.blank b₀,v⟩
  rw [z₀.zone]
  exact u.other

theorem InOrder.space (u : InOrder e y τ κ α P A₀ A) : Space (layout e) (raw α) := by
  refine ⟨(raw_zone _).trans u.zone,?_⟩
  rw [raw_full]
  exact (fixed_real u.pairs).2

open NR15.Root.Weave
theorem InOrder.strong (u : InOrder e y τ κ α P A₀ A) (w₀ : Wide n κ) :
    Strong (raw α) := by
  apply strong_of_wide (κ:=orderTag n κ) w₀ (raw_kept u.tape id) (raw_ripe _)
  intro l β a
  exact (no_raw_site α _ _ a).elim


end NR15.Port
