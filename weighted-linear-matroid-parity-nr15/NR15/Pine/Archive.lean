import NR15.Pine.Linked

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

def cell (a : Fin n → Fin n) (i : Fin n) : Set (Fin n) := {j | a j = a i}

def Shows (f : Replace.Packet F) (Z : Set (Fin n)) (t : ℕ) (a : Fin n → Fin n)
    (h : Fin n → Pile F) : Prop :=
  ∀ i ∈ Z, code f i.val t = Cedar.path (h i) (a i).val

structure Archive (n : ℕ) (f : Replace.Packet F) (a : Fin n → Fin n)
    (h : Fin n → Pile F) : Prop where
  form : Shape n f
  fetch : ∀ i, ∃ t, Shield n f (cell a i) t ∧ Shows f (cell a i) t a h

def FullRecord (n : ℕ) (f : Replace.Packet F) (a : Fin n → Fin n)
    (h : Fin n → Pile F) : Prop :=
  Shape n f ∧ ∀ i, film f i.val = Cedar.path (h i) (a i).val

theorem pin_of_path {w : Pile F} (e : Cedar.path w t = a₀ :: xs) : t = a₀.1 := by
  rcases Nat.eq_zero_or_pos w.2.1 with d|d
  · rw [Cedar.path,d,Cedar.trace] at e
    cases e
  rw [Cedar.cons_path d] at e
  exact congrArg Prod.fst (List.cons.inj e).1

theorem Shows.together (s : Shows f Z t a h) (b : Shield n f Z t) (d : k < t)
    (y : i ∈ Z) (m : i ∈ Old.area n f k) (w : j ∈ Old.area n f k) :
    a j = a i := by
  obtain ⟨r,v,e,c⟩ := b.form.peak b.bound d m
  have z := b.form.nested e (v.bound.trans_le b.bound) m c w
  have hj := s j (b.sub _ d i y m w)
  have hi := s i y
  exact Fin.ext ((pin_of_path (hj.symm.trans (v.read z))).trans
    (pin_of_path (hi.symm.trans (v.read c))).symm)

theorem Shows.cut (s : Shows f Z t a h) (b : Shield n f Z t)
    (z : cell a i ⊆ Z) : Shield n f (cell a i) t ∧ Shows f (cell a i) t a h := by
  refine ⟨⟨b.form,b.bound,?_⟩,fun j p => s _ (z p)⟩
  intro k d j c p l w
  exact (s.together b d (z c) p w).trans c

theorem FullRecord.archive (s : FullRecord n f a h) : Archive n f a h := by
  have b : Shield n f Set.univ f.1 := ⟨s.1,le_rfl,fun _ _ _ _ _ => Set.subset_univ _⟩
  have y : Shows f Set.univ f.1 a h := fun i _ => s.2 i
  exact ⟨s.1,fun i => ⟨_,y.cut b (Set.subset_univ _)⟩⟩

theorem paired (s : FullRecord n f a h) (y : Archive n g a h)
    (d : k < f.1) :
    ∃ l < g.1, PairedRow n f g k l ∧ Echo n f g (Old.area n f k) k l := by
  obtain ⟨i,p,_⟩ := s.1.named _ d
  obtain ⟨u,b,q⟩ := y.fetch i
  have w : Echo n f g (cell a i) f.1 u := fun j t => (s.2 j).trans (q _ t).symm
  have r : Shield n f (cell a i) f.1 := by
    have b₀ : Shield n f Set.univ f.1 := ⟨s.1,le_rfl,fun _ _ _ _ _ => Set.subset_univ _⟩
    have y₀ : Shows f Set.univ f.1 a h := fun i _ => s.2 i
    exact (y₀.cut b₀ (Set.subset_univ _)).1
  obtain ⟨l,v,h₀⟩ := w.seek r b d (i:=i) rfl p
  exact ⟨l,v.trans_le b.bound,h₀⟩


end NR15.Pine
