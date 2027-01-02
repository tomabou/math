import NR15.Reed.Dormant
import NR15.Pine.Ride
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Reed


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
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}
open NR53.Repair NR53.Repair.Actual.Forest Matrix NR15.Pine
variable {i₀ : Fin n}


structure Intact (n : ℕ) (f : Replace.Packet F) (μ : Fin n → Prop) (a : Fin n → Fin n)
    (h : Fin n → Pile F) : Prop where
  form : Shape n f
  fetch : ∀ i, ∃ t, Shield n f (cell a i) t ∧ Shows f (cell a i) t a h ∧
    ∀ k, t ≤ k → k < f.1 → ¬active f μ i k

theorem Intact.archive (s : Intact n f μ a h) : Archive n f a h := by
  refine ⟨s.form,?_⟩
  intro i
  obtain ⟨t,b,p,_⟩ := s.fetch i
  exact ⟨t,b,p⟩

theorem init (s : FullRecord n f a h) : Intact n f μ a h := by
  have b : Shield n f Set.univ f.1 := ⟨s.1,le_rfl,fun _ _ _ _ _ => Set.subset_univ _⟩
  have y : Shows f Set.univ f.1 a h := fun i _ => s.2 i
  refine ⟨s.1,fun i => ?_⟩
  obtain ⟨v,w⟩ := y.cut (i:=i) b (Set.subset_univ _)
  exact ⟨_,v,w,fun k d e => False.elim (Nat.not_le_of_lt e d)⟩

theorem Intact.preserves (s : Intact n f μ a h) (y : FullRecord n g a h) :
    Preserves g f μ := by
  intro k d z
  obtain ⟨i,p,_⟩ := s.form.named _ d
  obtain ⟨u,b,q,c⟩ := s.fetch i
  have w : Echo n f g (cell a i) u g.1 := fun j t => (q _ t).trans (y.2 j).symm
  have b₀ : Shield n g Set.univ g.1 := ⟨y.1,le_rfl,fun _ _ _ _ _ => Set.subset_univ _⟩
  have y₀ : Shows g Set.univ g.1 a h := fun i _ => y.2 i
  have r : Shield n g (cell a i) g.1 := (y₀.cut b₀ (Set.subset_univ _)).1
  exact w.seek b r (lt_of_not_ge fun e => c k e d ⟨p,z⟩) (i:=i) rfl p

theorem pop (s : Shows f (cell a i) t a h) (b : Shield n f (cell a i) t)
    (e : ∀ j ∈ cell a i, 0 < (h j).2.1)
    (m : ∀ j ∈ cell a i, h' j = Pile.pop (h j))
    (p : ∀ j ∈ cell a i, (Pile.top (h j)).2.1 = (a' j).val)
    (z : ∃ j ∈ cell a i, μ j) :
    ∃ k ≤ t, Shield n f (cell a i) k ∧ Shows f (cell a i) k a' h' ∧
      ∀ o, k ≤ o → o < t → ¬active f μ i o := by
  have w (j) (d : j ∈ cell a i) :
      code f j.val t = ((a i).val,(h j).1,(Pile.top (h j)).2.2.1) ::
        Cedar.path (h' j) (a' j).val := by
    rw [s j d,Cedar.cons_path (e _ d),m _ d,p _ d,show a j = a i from d]
  obtain ⟨k,r,hi,q⟩ := b.form.locate (i:=i) b.bound (w i rfl)
  have z' (j) (d : j ∈ cell a i) : j ∈ Old.area n f k ∧
      code f j.val k = Cedar.path (h' j) (a' j).val := by
    obtain ⟨l,v,hj,u⟩ := b.form.locate (i:=j) b.bound (w j d)
    have e' : l = k := b.form.unique b.bound v r (u.trans q.symm)
    subst l
    exact ⟨hj,(List.cons.inj ((v.read hj).symm.trans (w j d))).2⟩
  refine ⟨k,r.bound.le,b.drop r.bound.le,fun j d => (z' j d).2,?_⟩
  intro o d u h₀
  rcases d.eq_or_lt with rfl|v
  · obtain ⟨j,d,q⟩ := z
    exact h₀.2 j (z' _ d).1 q
  exact Set.disjoint_left.mp (r.end_at _ v u) hi h₀.1


end NR15.Reed
