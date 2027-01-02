import NR15.Tier.SvDistance
import NR53.TieLabLocalPairing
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

theorem old_paired (h : respects root α) (v : ∀ i j, root i = root j → (i ∈ Y₀ ↔ j ∈ Y₀)) :
    Paired Y₀ α := by
  induction α with
  | void => trivial
  | pair => exact v _ _ h
  | merge _ _ a b => exact ⟨a h.1,b h.2⟩
  | stretchBy _ _ a => exact a h

theorem inside_merge (b : Built r α π p σ T A₀) (c : Built r β π p σ T' B₀)
    (w : Disjoint α.zone β.zone) (x : FitsInside α A₀ J) (y : FitsInside β B₀ J) :
    FitsInside (.merge α β) (A₀.trans B₀) J := by
  have q : FitsInside (.merge α β) (A₀.trans B₀) (physical (form (A₀.trans B₀))) :=
    fun _ _ _ => rfl
  obtain ⟨l,u⟩ := q.join b.confined c.confined w
  rintro i j (a|a)
  · exact (l i j a).symm.trans (x i j a)
  exact (u i j a).symm.trans (y i j a)

theorem form_local (b : Built r α π p σ T A₀) (i j : Fin n)
    (u : physical (form A₀) i j ≠ 0) : α.together i j := by
  induction b with
  | void => exact False.elim (Forest.localized (confined_id F ∅) i j u).1
  | pair => exact Forest.localized (confined_id F _) i j u
  | @merge α β π p σ T U V W a b d l r =>
    rw [Forest.joint_form a.operator a.confined b.confined d,Matrix.add_apply] at u
    by_cases k : physical (form V) i j = 0
    · rw [k,zero_add] at u; exact Or.inr (r u)
    exact Or.inl (l k)
  | @raise α π p σ T A₀ l j v h A c _ m _ _ z e _ _ _ =>
    exact Forest.localized (c.confined.thenOp (isolated m z e)) _ _ u
  | adjust _ _ _ h => exact h u

theorem book_distance (b : Built r α π p σ T A₀)
    (p₁ : Paired Y₀ α) (full : α.zone = Set.univ) (q : Wedge.Legal p σ F₀)
    (h : Footprint false κ β root π' p' σ' J C M)
    (u : Closed Y₀ β) (eq : physical (forestForm F₀ A₀) = J)
    (g : Window p p' G l) (w : Pulls G M (mat A₀)) (z : 0 ≤ l) :
    radius Y₀ α ≤ 2*l := by
  obtain ⟨T',B₀,H₀,k,v,a,_,_,e⟩ := h.saved
  apply distance b p₁ full q k.clean.built u h.full a _ g _ z
  · apply Contacts.physical_unique
    exact eq.trans e.symm
  intro x
  rw [v];exact w x

end NR15.Radius
