import NR15.Pine.Archive
import NR15.Cedar.Unique
import NR53.TieLabMidInverse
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
variable {a a' : Fin n → Fin n} {h h' : Fin n → Pile F}

theorem Shows.pop (s : Shows f (cell a i) t a h) (b : Shield n f (cell a i) t)
    (e : ∀ j ∈ cell a i, 0 < (h j).2.1)
    (m : ∀ j ∈ cell a i, h' j = Pile.pop (h j))
    (p : ∀ j ∈ cell a i, (Pile.top (h j)).2.1 = (a' j).val) :
    ∃ k, Shield n f (cell a i) k ∧ Shows f (cell a i) k a' h' := by
  have w (j) (d : j ∈ cell a i) :
      code f j.val t = ((a i).val,(h j).1,(Pile.top (h j)).2.2.1) ::
        Cedar.path (h' j) (a' j).val := by
    rw [s j d,Cedar.cons_path (e _ d),m _ d,p _ d,show a j = a i from d]
  obtain ⟨k,r,hi,q⟩ := b.form.locate (i:=i) b.bound (w i rfl)
  refine ⟨k,b.drop r.bound.le,?_⟩
  intro j d
  obtain ⟨l,v,hj,u⟩ := b.form.locate (i:=j) b.bound (w j d)
  have e' : l = k := b.form.unique b.bound v r (u.trans q.symm)
  subst l
  exact (List.cons.inj ((v.read hj).symm.trans (w j d))).2

theorem Archive.lower {R : Middle.Layer F n} (s : Archive n f R.top h)
    (fixed : ∀ i, R.top (R.top i) = R.top i) (v : Middle.Division R h h') :
    Archive n f R.child h' := by
  refine ⟨s.form,?_⟩
  intro i
  have u : cell R.child i ⊆ cell R.top i := by
    intro j d
    exact (v.above j).symm.trans ((congrArg R.top (show R.child j = R.child i from d)).trans
      (v.above i))
  obtain ⟨t,b,p⟩ := s.fetch i
  rcases v.rule _ (fixed i) with k|⟨D,P,w,g⟩
  · have p' : Shows f (cell R.top i) t R.child h' := by
      intro j y
      rw [k.child _ y,k.pile _ y,p _ y,show R.top j = R.top i from y]
    exact ⟨_,p'.cut b u⟩
  obtain ⟨l,b',p'⟩ := p.pop (h':=h') (a':=R.child) b
    g.branch.points.exists_at g.pile (fun j y => by rw [g.child _ y,g.branch.points.head _ y])
  exact ⟨_,p'.cut b' u⟩

theorem collapsed (s : FullRecord n f a h) (y : Archive n g a h) (v : Distinct n g)
    (d : k < l) (m : l < f.1) (z : Old.area n f k = Old.area n f l)
    (e : (f.2.1.2 k).1 = (f.2.1.2 l).1) : False := by
  obtain ⟨r,u,c,w⟩ := paired s y m
  have r₀ := s.1.shield m
  have b := y.form.shield u
  rw [← c.zone] at b
  obtain ⟨i,p,_⟩ := s.1.named _ (d.trans m)
  obtain ⟨q,j,C,_⟩ := w.seek r₀ b d (z ▸ p) p
  have x' := (c.data ⟨i,z ▸ p⟩).1
  have y' := (C.data ⟨i,p⟩).1
  exact j.ne (v q (j.trans u) r u (C.zone.symm.trans (z.trans c.zone))
    (y'.symm.trans (e.trans x')))

theorem unjoined (s : FullRecord n f a h) (y : Archive n g a h) (v : Distinct n g) :
    Distinct n f := by
  intro k p l q z e
  rcases lt_trichotomy k l with d|d|d
  · exact False.elim (collapsed s y v d q z e)
  · exact d
  exact False.elim (collapsed s y v d p z.symm e.symm)


end NR15.Pine
