import NR15.Reed.Intact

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


theorem Intact.lower {R : Middle.Layer F n} (s : Intact n f μ R.top h)
    (fixed : ∀ i, R.top (R.top i) = R.top i) (v : Middle.Division R h h')
    (q : Bank.Solo R) (m : i₀ ∈ Bank.area R) (y : μ i₀) :
    Intact n f μ R.child h' := by
  refine ⟨s.form,?_⟩
  intro i
  have u : cell R.child i ⊆ cell R.top i := by
    intro j d
    exact (v.above j).symm.trans ((congrArg R.top (show R.child j = R.child i from d)).trans
      (v.above i))
  obtain ⟨t,b,p,c⟩ := s.fetch i
  rcases v.rule _ (fixed i) with k|⟨D,P,w,g⟩
  · have p' : Shows f (cell R.top i) t R.child h' := by
      intro j y
      rw [k.child _ y,k.pile _ y,p _ y,show R.top j = R.top i from y]
    obtain ⟨b',v'⟩ := p'.cut b u
    exact ⟨_,b',v',c⟩
  have x : i ∈ Bank.area R := show 0 < R.hours i by rw [g.time i rfl];exact g.branch.pos
  obtain ⟨l,_,b',p',a₀⟩ := pop (μ:=μ) (h':=h') (a':=R.child) p b
    g.branch.points.exists_at g.pile (fun j y => by rw [g.child _ y,g.branch.points.head _ y])
    ⟨i₀,q _ m _ x,y⟩
  obtain ⟨b'',v'⟩ := p'.cut b' u
  exact ⟨_,b'',v',fun o d z => if r : o < t then a₀ o d r else c o (Nat.le_of_not_gt r) z⟩

variable {u₀ u₁ : Bank.Old F n} {src : Meter.Source F n}

theorem Intact.step {g : Bank.Page} (q : Meter.Step src u₀ u₁ g i)
    (s : Intact n f μ u₀.owner u₀.pile) (y : ∀ j ∈ src.hit, μ j) :
    Intact n f μ u₁.owner u₁.pile := by
  obtain ⟨r,b,_,w⟩ := q.slot.actual
  obtain ⟨_,p,_⟩ := q.state.forest
  have z := p.fixed
  rw [b.first] at s z
  rw [b.next]
  exact s.lower z b.divided b.one (w ▸ (show i ∈ Slope.cell u₀ i from rfl)) (y i q.hot.hit)

theorem Intact.train {g : Mem Bank.Page}
    (q : Pursuit.Train src Z g d u₀ u₁ i U k t)
    (s : Intact n f μ u₀.owner u₀.pile) (y : ∀ j ∈ src.hit, μ j) :
    Intact n f μ u₁.owner u₁.pile := by
  induction q with
  | one _ _ h _ => exact s.step h y
  | more _ _ h _ ih => exact ih (s.step h y)

theorem Intact.route {g : Mem Chain.Strip}
    (q : Descent.Route src g d u₀ u₁ k t)
    (s : Intact n f μ u₀.owner u₀.pile) (y : ∀ j ∈ src.hit, μ j) :
    Intact n f μ u₁.owner u₁.pile := by
  induction q with
  | nil => exact s
  | cons f _ ih =>
    obtain ⟨_,_,_,v,_⟩ := f.data
    exact ih (s.train v y)


end NR15.Reed
