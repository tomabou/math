import NR15.Tier.WbBalance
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


variable {q : Fin n → Y} {δ : ℤ} {init : Fin n → ℤ}
open NR15.Small.Screen.Dual Gauge


theorem total_of_book (h : Footprint r κ β root π p σ J C M) :
    ∑ i, p i = (∑ i, π i) + balance β := by
  obtain ⟨T,A₀,H₀,f,_⟩ := h.saved
  have t := charged f.taped
  rwa [show zoneRows β = univ by ext i;simp [in_zoneRows,h.full]] at t

theorem Window.post (w : Window P p D δ)
    (a : Carries p p' G) (h : IsUnit G) (v : (∑ i, p i) = ∑ i, p' i) :
    Window P p' (G*D) δ := by
  refine ⟨h.mul w.unit,?_,?_⟩
  · intro i j z
    obtain ⟨k,t,u⟩ := mul_trace z
    have := w.front k j u
    have := a i k t
    omega
  rw [Matrix.mul_inv_rev]
  intro i j z
  obtain ⟨k,t,u⟩ := mul_trace z
  have := w.back i k t
  have := a.inverse v k j u
  omega

open Retie in
theorem polish_window (e : ChildrenAt τ q a κ β K D M W π p P color)
    (w : Window P p D δ)
    (cost : ∀ i, π i = fees i.val) :
    ∃ D' N, Retie.Polished τ q a (Retie.next n κ fees) β K D' N W π (Retie.price n κ fees) P color ∧
      Window P (Retie.price n κ fees) D' δ := by
  obtain ⟨J,z⟩ := e.book
  obtain ⟨E,N,h,v,l⟩ := pack (color:=rowBits n a) z cost e.signs
  have f := v.map_local e.sub
  have k := h.pull.recover f.1 f.2 (z.map_local e.sub).1
  have t := (total_of_book z).trans (total_of_book v).symm
  rw [same_group k,transport_comp] at v
  exact ⟨E*D,N,⟨⟨e.rows,e.toll,e.signs,e.sub,k.comp e.split,h.unit.mul e.unit,
    h.keep.comp e.price,merge_shades h.shade e.sides,h.pull.comp e.link,J,forget v⟩,
    ⟨J,v⟩,l⟩,w.post h.keep h.unit t⟩

end NR15.Radius
