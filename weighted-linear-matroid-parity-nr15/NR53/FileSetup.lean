import NR53.FileRows

/-! The old, possibly closed dictionary carries normalized pins, formation prices and columns on its actual physical axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

structure Archived (a : Layout p S n) (α : Spin.Structure (Fin n)) (q : Fin n → ℤ)
    (x : Tableau F) (m₀ : Bool) (t : Replace.Packet F) : Prop where
  sites : Aligned a α
  uniform : α.uniform (signs fun i => x.1.2.1 i.val)
  other : ∀ i ∉ α.zone, q i = x.2 i.val
  length : t.1 = α.nodes
  stored : ∃ P₀ A₀, ∃ H₀ : Form F (Fin n → F), Spin.Kept (orderTag n t).Known m₀ 0 α (fun i => x.2 i.val) q
      (signs fun i => x.1.2.1 i.val) P₀ A₀ ∧
    Wedge.Legal q (signs fun i => x.1.2.1 i.val) H₀ ∧
    (∀ i k, α.together i k → H₀.val (axis F i) (axis F k) = 0) ∧
    Spin.physical (Spin.forestForm H₀ A₀) = readable n x

theorem sign_odd (side : Fin n → Bool) (i : Fin n) : signs side i % 2 = 1 := by
  cases h : side i <;> simp [signs,h]

theorem same_board (z : Flip.Encodes x.1 C side) : readable n x = C := by
  ext i j;exact z.read i j

theorem Archived.prepare (f : Archived a α q x m₀ t) (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T)
    (m : BaseForm A J S a C) (z : Flip.Encodes x.1 C side) :
    ∃ P₀ A₀, ∃ H₀ : Form F (Fin n → F), Spin.physical (Spin.forestForm H₀ A₀) = C ∧
      Postorder.Prepared (orderJob (revision n r p v l u x) t) (Equiv.refl (Fin n))
        m₀ α (fun i => x.2 i.val) q (signs side) P₀ A₀ H₀ (a.order (J ∆ K)) (a.cuts T) := by
  obtain ⟨P₀,A₀,H₀,h,j,b,y⟩ := f.stored
  rw [same_board z] at y
  have U := f.uniform
  rw [show (fun i : Fin n => x.1.2.1 i.val) = side from funext z.color] at h j U
  refine ⟨P₀,A₀,H₀,y,h,f.length,⟨fun _ => rfl,g.names.real_bits g.mask c,?_⟩,
    sign_odd _,U,j,b,f.sites.closed _,Spin.legs_nodup a.pair (nodup_toList _) _,
    f.sites.real _,(a.singles _).1,f.sites.separate _,g.cost.zero f.other f.sites e,?_⟩
  · intro i h k
    rw [y]
    exact g.names.gather_at g.mask c z i h k
  · rw [y,← Layout.used,Layout.corners]
    apply (m.test _ _ e.sub).mpr
    rw [symmDiff_symmDiff_cancel_left]
    exact e.basis

end NR53.Branched
