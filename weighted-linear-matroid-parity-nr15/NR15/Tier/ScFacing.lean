import NR15.Tier.SbParcel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}


def OrdLeg (book : Layout p T n) (i j : Fin n) :=
  ∃ k, i = book.leg (k,true) ∧ j = book.leg (k,false)

theorem legs_of (m : Built b α π P σ Y A) (z₀ : α.zone ⊆ Set.range book.leg)
    (d : ∀ V, α.Closed (book.order V)) :
    α.Pairs (fun i j => OrdLeg book i j ∨ OrdLeg book j i) := by
  induction m with
  | void => trivial
  | @pair i j _ _ _ a _ _ =>
    obtain ⟨⟨k,b⟩,e⟩ := z₀ (show i ∈ _ by simp [Structure.zone])
    have w : j ∈ book.order {k} ↔ i ∈ book.order {k} := d _
    rw [leg_test,leg_test] at w
    change OrdLeg book j i ∨ OrdLeg book i j
    cases b
    · exact .inl ⟨k,(w.mpr (.inl e.symm)).resolve_left (fun t => a (e.symm.trans t.symm)),e.symm⟩
    exact .inr ⟨k,e.symm,(w.mpr (.inr e.symm)).resolve_right (fun t => a (e.symm.trans t.symm))⟩
  | merge _ _ _ s t =>
    exact ⟨s (Set.subset_union_left.trans z₀) (fun V => (d V).1),
      t (Set.subset_union_right.trans z₀) (fun V => (d V).2)⟩
  | raise _ _ _ _ _ _ _ _ _ h => exact h z₀ d
  | adjust _ _ _ h => exact h z₀ d

theorem Catalog.certify (u : Catalog X root f book) (t : β.Pairs (OrdLeg book))
    (v : ∀ i ∈ X, Even (π i + π (f i))) :
    β.Pairs (fun i j => restricted X root i = i ∧ restricted X root j = i) ∧
      β.EvenFees π := by
  induction β with
  | void => exact ⟨trivial,trivial⟩
  | pair i j =>
    obtain ⟨a,rfl,rfl⟩ := (show OrdLeg book i j from t)
    constructor
    · change restricted X root _ = _ ∧ restricted X root _ = _
      rw [restricted,restricted,ite_eq_left (u.inside _ _),ite_eq_left (u.inside _ _),u.head,u.head]
      exact ⟨rfl,rfl⟩
    have h := v _ (u.inside a false)
    rw [u.mate,Bool.not_false] at h
    rw [Structure.EvenFees]
    obtain ⟨k,e⟩ := h
    omega
  | merge _ _ s r =>
    obtain ⟨a,b⟩ := s t.1
    obtain ⟨c,d⟩ := r t.2
    exact ⟨⟨a,c⟩,⟨b,d⟩⟩
  | stretchBy _ _ h => exact h t

theorem Catalog.even (u : Catalog X root f book)
    (y : Assigned book X P π) (a : ∀ i ∈ X, Even (P i + P (f i))) :
    ∀ i ∈ X, Even (π i + π (f i)) := by
  intro i h
  rw [u.zone] at h
  obtain ⟨⟨j,b⟩,rfl⟩ := h
  have d := a _ (u.inside j false)
  rw [u.mate,Bool.not_false] at d
  rw [u.mate]
  cases b
  · exact (y j (u.inside j false)).symm ▸ d
  rw [Bool.not_true,add_comm,y j (u.inside j false)]
  exact d

structure LocalFolio (file : Refill.File F) (β : Spin.Structure (Fin n)) (X : Set (Fin n))
    (root : Fin n → Fin n) (π P : Fin n → ℤ) (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (J : Matrix (Fin n) (Fin n) F) (pin : Fin n → Fin n)
    (G₀ : Fin n → FamilyOut F (Fin n)) : Prop where
  size : file.width = n
  zone : β.zone = X
  parts : ∃ γ Y, Equivalent β γ ∧ Tops file J (restricted X root) π P file.count γ A Y pin G₀

theorem inscribe (u : Catalog X root f book) (v : Lot X root f)
    (a : Branched.Aligned book β) (w : ∀ i ∈ X, Even (π i + π (f i)))
    (d : Orders file true 0 β π P (tones n file.rows) Y A)
    (b : Blank β O) (k : file.count = β.nodes)
    (fees : ∀ i ∈ X, π i = file.table.2 i.val)
    (name : ∀ i, file.root i.val = (restricted X root i).val) (l : file.width = n) :
    ∃ pin G₀, LocalFolio file β X root π P A (physical (forestForm O A)) pin G₀ := by
  obtain ⟨γ,T',e,t,m,_⟩ := d.orient (legs_of d.kept.taped.built a.zone.subset a.closed)
    (Branched.sign_odd _)
  obtain ⟨r,g⟩ := u.certify t w
  have z := a.zone.trans u.zone.symm
  obtain ⟨pin,G₀,y⟩ := Refill.complete m v.binary name r g
    (fun i h => fees _ ((e.zone.trans z) ▸ h)) (fun _ _ => rfl) (k.trans e.nodes.symm) (e.blank b)
  exact ⟨pin,G₀,l,z,γ,T',e,y⟩

end NR53.Repair.Actual.Middle.Veil
