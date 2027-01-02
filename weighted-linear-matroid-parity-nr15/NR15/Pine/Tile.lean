import NR15.Pine.Grab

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

variable {f₀ : Replace.Packet F}

theorem PairedRow.symm (c : PairedRow n f g k l) : PairedRow n g f l k :=
  ⟨c.zone.symm,fun i m => (c.col i (c.zone.symm ▸ m)).symm⟩

theorem PairedRow.trans (c : PairedRow n f g k l) (d : PairedRow n g f₀ l t) :
    PairedRow n f f₀ k t :=
  ⟨c.zone.trans d.zone,fun i m => (c.col i m).trans (d.col i (c.zone ▸ m))⟩

def Preserves (f g : Replace.Packet F) (μ : Fin n → Prop) :=
  ∀ k < g.1, Calm μ (Old.area n g k) →
    ∃ l < f.1, PairedRow n g f k l ∧ Echo n g f (Old.area n g k) k l

theorem Preserves.trans (w : Preserves f g μ) (v : Preserves g f₀ μ) : Preserves f f₀ μ := by
  intro k d z
  obtain ⟨l,e,a,b⟩ := v k d z
  obtain ⟨r,p,c,y⟩ := w _ e (a.zone ▸ z)
  exact ⟨_,p,a.trans c,fun i m => (b i m).trans (y i (a.zone ▸ m))⟩

open NR53.Wedge.Spin.Fold NR53.Branched.Reduce NR53.Branched.Reduce.Peel

theorem archived {ys : List (Slip F (Fin n))} (s : FullRecord n f a h)
    (y : Archive n g a h) (w : Separate n g μ)
    (b : Stack n f ys) (u : Mast.Plain ys) (x : Tableau F) (d : Shape n (removed n x f).2) :
    Preserves g (removed n x f).2 μ := by
  have t : Partners id (twos (Spin.Fold.fold ys)) := by rw [u.compact.empty];simp [Partners]
  have l := Reduce.stack b.2 b.1
  have m : Stack n (removed n x f).2 (broad (Spin.Fold.fold ys)) :=
    (Reduce.Peel.gather (π:=fun i => x.2 i.val) l t (p₀:=x.2) (fun _ => rfl)).1
  rw [u.compact.clear] at m
  apply Preserves.trans (g:=f) (fun k c _ => paired s y c)
  exact fun k e a => compare s.1 d b m (pure (separated s y w) b.2).symm e a

structure Condition (n : ℕ) (X : Refill.File F) (μ : Fin n → Prop) : Prop where
  valid : Legal n X.tape
  form : Shape n X.tape
  order : ∀ k < X.count, Calm μ (Old.area n X.tape k) →
    Earlier n X.tape (Old.area n X.tape k) X.count
  rule : ∀ k < X.count, Calm μ (Old.area n X.tape k) → Wins X n k ∧ Narrow X n k

theorem pair_rules (a₀ : Series n X (Old.area n X.tape k))
    (b₀ : Series n Y (Old.area n X.tape k)) (s₀ : Shape n X.tape) (s₁ : Shape n Y.tape)
    (d : k < X.count) (p : l < Y.count) (c : PairedRow n X.tape Y.tape k l)
    (w : Echo n X.tape Y.tape (Old.area n X.tape k) k l)
    (e : ∀ i ∈ Old.area n X.tape k, X.table.2 i.val = Y.table.2 i.val)
    (r₀ : Wins X n k ∧ Narrow X n k) : Wins Y n l ∧ Narrow Y n l := by
  refine ⟨transferred a₀ b₀ s₀ s₁ d p c w e r₀.1,?_⟩
  have h := s₀.shield d
  have h₀ := s₁.shield p
  rw [← c.zone] at h₀
  have z := linked a₀ b₀ e h h₀ w le_rfl
  obtain ⟨m,g⟩ := facts a₀.valid b₀.valid c d p
  intro j t i a₁ y
  have i₀ : i ∈ Old.area n X.tape k := (m.area _).mp a₁
  have j₀ : j ∈ Old.area n X.tape k := by
    obtain ⟨j',w',t'⟩ := s₀.named k d
    have eq : j' = j := Fin.ext (t'.symm.trans ((m.pin j).mpr t))
    exact eq ▸ w'
  have v := r₀.2 _ ((m.pin j).mpr t) _ ((m.area _).mp a₁) ((g i a₁).symm ▸ y : X.vectors k i.val ≠ 0)
  rw [z.price _ i₀,z.price _ j₀,m.len] at v
  exact v


theorem Condition.adopt (a : Condition n X μ) (v : Preserves X.tape Y.tape μ)
    (s : Sorted n Y.tape) (b : Legal n Y.tape)
    (e : ∀ k < Y.count, ∀ i ∈ Old.area n Y.tape k, X.table.2 i.val = Y.table.2 i.val) :
    Condition n Y μ := by
  have h : Marked n Y.tape Y.count := b.valid s
  have f₀ : Shape n Y.tape := (fromSorted (Z:=Set.univ) h).1
  refine ⟨b,f₀,fun _ _ _ => (fromSorted h).2,?_⟩
  intro k d z
  obtain ⟨l,p,c,w⟩ := v _ d z
  have q : Calm μ (Old.area n X.tape l) := c.zone ▸ z
  rw [c.zone] at w
  have r := e k d
  rw [c.zone] at r
  exact pair_rules ⟨a.valid,a.order _ p q⟩ ⟨b,(fromSorted h).2⟩
    a.form f₀ p d c.symm w.symm r (a.rule _ p q)

end NR15.Pine
