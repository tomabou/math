import NR15.Pine.Form

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}

open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}

theorem Shape.unique (h : Shape n f) (p : t ≤ f.1) (a : Top n f t k) (b : Top n f t l)
    (q : (f.2.1.2 k).1 = (f.2.1.2 l).1) : k = l := by
  obtain ⟨i,m,e⟩ := h.named _ (a.bound.trans_le p)
  obtain ⟨j,w,g⟩ := h.named _ (b.bound.trans_le p)
  have r : i = j := Fin.ext (e.symm.trans (q.trans g))
  subst j
  rcases lt_trichotomy k l with c|c|c
  · exact False.elim (Set.disjoint_left.mp (a.end_at _ c b.bound) m w)
  · exact c
  exact False.elim (Set.disjoint_left.mp (b.end_at _ c a.bound) w m)

theorem Echo.incl (w : Echo n f g Z t u)
    (a : Top n f t k) (b : Top n g u l) (h : Shield n g Z u)
    (y : Old.area n f k ⊆ Z) (q : (f.2.1.2 k).1 = (g.2.1.2 l).1) :
    Old.area n f k ⊆ Old.area n g l := by
  intro i e
  obtain ⟨r,v,p,m⟩ := h.form.locate (i:=i) h.bound ((w i (y e)).symm.trans (a.read e))
  have d : r = l := h.form.unique h.bound v b (m.trans q)
  exact d ▸ p

theorem Echo.mirror (w : Echo n f g Z t u)
    (a : Top n f t k) (h : Shield n f Z t) (b : Shield n g Z u)
    (y : Old.area n f k ⊆ Z) : ∃ l, Top n g u l ∧ Old.area n f k = Old.area n g l := by
  obtain ⟨i,e,_⟩ := h.form.named _ (a.bound.trans_le h.bound)
  obtain ⟨r,v,p,m⟩ := b.form.locate (i:=i) b.bound ((w i (y e)).symm.trans (a.read e))
  exact ⟨r,v,Set.Subset.antisymm (w.incl a v b y m.symm)
    (w.symm.incl v a h (b.sub _ v.bound i (y e) p) m)⟩

structure PairedRow (n : ℕ) (f g : Replace.Packet F) (k l : ℕ) : Prop where
  zone : Old.area n f k = Old.area n g l
  col : ∀ i ∈ Old.area n f k, item f k i.val = item g l i.val

theorem Echo.pair (w : Echo n f g Z t u)
    (a : Top n f t k) (b : Top n g u l)
    (y : Old.area n f k ⊆ Z) (q : Old.area n f k = Old.area n g l) :
    PairedRow n f g k l ∧ Echo n f g (Old.area n f k) k l := by
  have h (i) (e : i ∈ Old.area n f k) := List.cons.inj
    ((a.read e).symm.trans ((w i (y e)).trans (b.read (q ▸ e : i ∈ Old.area n g l))))
  exact ⟨⟨q,fun i e => (h i e).1⟩,fun i e => (h i e).2⟩


end NR15.Pine
