import NR15.Bridge.History
import NR15.Leaflet.Exact
import NR15.Contact.Fit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bridge

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}
open NR53.Repair NR53.Repair.Actual.Forest
variable {G : Matrix (Fin n) (Fin n) F}
open NR53.Repair.Actual NR53.Phys NR53.Wedge.Spin.Crop
variable {m : ℕ} {e : Fin n ↪ Fin m} {a₀ : Layout p S m} {a₁ : Layout p T n}
  {α₀ : Spin.Structure (Fin m)} {π₀ ρ₀ q₀ s₀ : Fin m → ℤ}
  {B₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {M₀ N₀ : Matrix (Fin m) (Fin m) F} {H₀ : Form F (Fin m → F)}
  {Z₀ : List (Fin m)} {P₀ : FamilyOut F (Fin m)} {b₀ : Bool}
  {D : Matrix (Fin n) (Fin n) F}
  {W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
variable {τ ν : Reprice.Task (Ordinary.Name p T) n}
  {v : Addr} {l : Ordinary.Answer} {d k : ℕ} {x : Tableau F}
  {z : Front.Cabinet F} {q' : Fin n → ℤ}
  {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open NR53.Branched.Restart
open scoped Classical
open NR53.Front NR53.Repair.Actual.Middle
variable {R : Matrix (Fin n) (Fin n) F}
  {W' : (Fin n → F) →ₗ[F] (Fin n → F)}
open NR53.Branched.Refill NR53.Phys.Reader NR53.Phase NR53.Substitute.Pool
variable [NeZero n]
variable {pack : Package F} {old newer labels : Mem Bool} {tags : Mem ℕ}
  {cut₀ cap : ℕ} {dep : Depot F} {u : Ordinary.Answer}

theorem supported (a : Supports A w L K T l τ pack α q P B H) :
    let z := start (convert pack).1 0
    evalAt n z.1.1.1.2 = q ∧
    Phys.View (topForm H B) (Recording.label τ) (piles n z)
      (currentPin n z) (Spin.physical H) (fun i => mat B (axis F i)) ∧
    (∀ i j, currentPin n z i = currentPin n z j → Spin.physical H i j = 0) := by
  obtain ⟨f,G,u⟩ := a.full
  have b := u.reading a.marks a.uniform (v:=pack.2.1)
  exact ⟨u.price,by rw [show (convert pack).1 = depot pack.1 pack.2.1 pack.2.2 from rfl,u.decode,b.1]; exact u.trace,
    fun i j h => u.same (((congrFun b.1 i).symm.trans h).trans (congrFun b.1 j))⟩

theorem same_basis (a : Supports A (markedCost c (chosen p old)) L K T l τ pack α q P B H)
    (b : Challenge τ A c L K l v d old newer tags cut₀ cap
      (start (convert pack).1 0) (convert pack).2.1 R W) :
    mat B = W := by
  obtain ⟨_,w,f⟩ := supported a
  have k : Graded (topForm H B) (shade n (start (convert pack).1 0)) Bool.not := by
    rw [← b.side,← a.sync.fields]
    exact (Contact.holds b.holds).2.graded
  have u := a.built
  obtain ⟨R',s,_⟩ := roots_available b.width b.proper w
    (mat_bij u.operator (vac_ne u.confined.one)).1 (H.table_alt _) f b.roots.valid b.separate
    b.roots.shelves b.roots.parity a.basis.alt (graded_off k)
  exact Leaflet.unique s b.roots (Phys.Reader.binary _)


end NR15.Bridge
