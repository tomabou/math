import NR15.Labels.Strict
import NR15.Labels.Payment
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Labels

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}

structure Exchange (A : Mat F r p) (L : Prices r h) (c : Fin p → ℤ)
    (a : Layout p S n) (J K : Selection p) (T : Selection r)
    (M N : Matrix (Fin n) (Fin n) F) : Prop where
  before : NR53.Feasible A (markedCost c J) L J S
  unique : Root.NoNeutral A (markedCost c J) L J S
  base : BaseForm A J S a M
  tie : Tight A (markedCost c J) L J S K T
  pivot : Principal (a.used (J ∆ K) T) M N

structure Updated (A : Mat F r p) (L : Prices r h) (c : Fin p → ℤ) (a : Layout p S n)
    (J K : Selection p) (T : Selection r) (N C : Matrix (Fin n) (Fin n) F)
    (α : Spin.Structure (Fin n)) (ρ π q : Fin n → ℤ) : Prop where
  sub : T ⊆ S
  base : BaseForm A K T (a.restrict sub) C
  old : Rates (a.restrict sub) K (markedCost c J) L ρ
  new : Rates (a.restrict sub) K (markedCost c K) L π
  singletons : weight q (a.cuts T) = 2*NR53.cost L.price (S \ T)
  agree : Height.Equivalent α (a.cuts T) C N

theorem witness (g : Exchange A L c a J K T M N) (v : Updated A L c a J K T N C α ρ π q)
    (d : Aligned a α) (e : Built b α π q s P B)
    (k : Pick α X) (y : X.Perm (a.order (J ∆ K))) :
    Height.Witness α C ρ X (a.cuts T) := by
  have t : Height.Feasible M (a.used (J ∆ K) T) :=
    (physical g.base g.tie.sub (List.Perm.refl _)).mpr
      (by rw [symmDiff_symmDiff_cancel_left];exact g.tie.basis)
  obtain ⟨u,f⟩ := g.pivot.reorder g.base.alt t.1 t.2 (y.symm.append_right (a.cuts T))
  exact Height.inverse_witness e k g.base.alt
    ⟨(y.append_right (a.cuts T)).nodup_iff.mpr t.1,u⟩ f
    (strict g.before g.unique g.base d e (fun V => v.old.fee V) y) v.agree
    (fixed (g.before.exchange g.tie) v.old v.base (d.restrict v.sub) e)

theorem bound (g : Exchange A L c a J K T M N) (v : Updated A L c a J K T N C α ρ π q)
    (d : Aligned a α) (e : Kept κ.Known b 0 α π q s P B)
    (h : κ.count = α.nodes) (o : ∀ i, s i % 2 = 1) (r : Blank α H) (l : Legal q s H)
    (m : Spin.physical (forestForm H B) = C)
    (k : Pick α X) (y : X.Perm (a.order (J ∆ K))) :
    Height.Limited κ α X (56*((J ∆ K).card:ℤ)+8) := by
  apply Height.certificate e h
  intro cut chosen
  exact (Height.physical_count e o k chosen r l m (witness g v d e.clean.built k y)
    (d.separate T) (a.even g.base.basis g.tie.basis g.tie.sub)).trans
    (exact_payment g.tie v.new y v.singletons)


end NR15.Labels
