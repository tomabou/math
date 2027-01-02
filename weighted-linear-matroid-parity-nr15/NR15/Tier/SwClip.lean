import NR15.Tier.SwBook
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

theorem kept_none (h : Kept chk r o α π p σ T A₀) (e : α.nodes = 0) (m : ℕ) :
    Kept chk r m α π p σ T A₀ := by
  induction h generalizing m with
  | void => exact .void
  | pair a b c => exact .pair a b c
  | merge _ _ d u v =>
    rw [Structure.nodes,Nat.add_eq_zero_iff] at e
    exact .merge (u e.1 _) (v e.2 _) d
  | raise => simp [Structure.nodes] at e
  | adjust _ x y u => exact .adjust (u e m) x y

def Clip (chk : Check F (Fin n)) (r : Bool) (o : ℕ) (L : Set (Fin n))
    (root : Fin n → Fin n) (π σ : Fin n → ℤ) (J : Matrix (Fin n) (Fin n) F) (m : ℕ) :=
  ∃ β p T A₀, Kept chk r o β π p σ T A₀ ∧ β.zone = L ∧ β.nodes = m ∧
    respects root β ∧ FitsInside β A₀ J

theorem Clip.adjust (u : Clip chk r o L root π σ J m) (odd : ∀ i, σ i % 2 = 1)
    (e : ∀ i ∈ L, π i = π' i ∧ σ i = σ' i) :
    Clip chk r o L root π' σ' J m := by
  obtain ⟨β,p,T,B,h,y,d,w,f⟩ := u
  refine ⟨β,p,T,B,.adjust h odd ?_,y,d,w,f⟩
  intro i k
  have q := e i (y ▸ k)
  exact ⟨q.1,rfl,q.2⟩

theorem Clip.merge (u : Clip chk r o α.zone root π σ J (min m α.nodes))
    (v : Clip chk r (o+α.nodes) β.zone root π σ J (m-α.nodes))
    (d : Disjoint α.zone β.zone) (odd : ∀ i, σ i % 2 = 1) :
    Clip chk r o (α.zone ∪ β.zone) root π σ J m := by
  obtain ⟨γ,p,T,A,h,x,t,b,f⟩ := u
  obtain ⟨δ,q,U,B,g,y,w,c,k⟩ := v
  have z : Disjoint γ.zone δ.zone := by rwa [x,y]
  let p' := fun i => if i ∈ γ.zone then p i else q i
  have h' : Kept chk r o γ π p' σ T A :=
    .adjust h odd (fun _ a => ⟨rfl,(ite_eq_left a).symm,rfl⟩)
  have g₀ : Kept chk r (o+γ.nodes) δ π q σ U B := by
    rcases le_total m α.nodes with e|e
    · exact kept_none g (by omega) _
    rw [t,min_eq_right e];exact g
  have g' : Kept chk r (o+γ.nodes) δ π p' σ U B :=
    .adjust g₀ odd (fun _ a => ⟨rfl,(ite_eq_right (Set.disjoint_left.mp z.symm a)).symm,rfl⟩)
  refine ⟨_,_,_,_,.merge h' g' z,?_,?_,⟨b,c⟩,
      inside_merge h'.clean.built g'.clean.built z f k⟩
  · rw [Structure.zone,x,y]
  rw [Structure.nodes];omega

end NR15.Radius
