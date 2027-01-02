import NR53.TieLabMidOriginal

/-! Target and transition data produced at the start of the ascent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Ordinary Phase NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J V : Selection p} {S : Selection r}
  {w : Fin p → ℤ} {L : Prices r h} {d : ℕ} {v : Addr} {l : Answer}
  {τ : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {H : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i j : Fin n}
local notation "rc" => (Sum.inl : Fin p → Name p S)
open Postorder Postorder.Split Branched.Refill Branched.Rescan.Renew
open Phys.Reader.Collect.Balance
variable {old newer : Mem Bool} {cap : ℕ} {s : Raise.Batch F} {z' : Cabinet F}
  {C₀ : Matrix (Fin n) (Fin n) F}
open Contacts.Remap
variable {cuts : Postorder.Split.Table} {pos : Mem ℕ} {out : Raise.Done F}
  {ν : Reprice.Task (Ordinary.Name p S) n}
variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F}

set_option maxHeartbeats 1300000 in
theorem Linked.at_level [NeZero n] (y : Linked z K N out.1 β P A₁ G D out.2.1 H)
    (e : Branched.Aligned (Branched.layout τ) β)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (a : ν.place = τ.place) (c : Tolls ν (leafValues n out.1))
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (d₀ : s.rows ≤ n) (b : Splice.Sound n out.2)
    (h : Flip.Encodes out.1.1 (readable n out.1) (rowBits n s.rows))
    (v : shade n z = rowBits n s.rows)
    (R : ℕ) (Z : Grid F) :
    let a₀ := discharge n s.rows labels out R Z
    Levelled ν (currentPin n z) a₀.1 a₀.2 (transport D K) (Old.basis n out.2.1 out.2.1.1) := by
  obtain ⟨γ,g⟩ := y.post e u t
  have x := g.tiled d₀ b h
  obtain ⟨_,k⟩ := y.kept
  have sh := y.shift.shade
  have gr := sh.cross (graded_off u.graded)
  rw [v] at sh gr

  have same : Recording.label ν = Recording.label τ := by
    funext i
    simp only [Recording.label,Reprice.Task.name,Reprice.Task.snd,a]
  rw [Actual.Old.final_basis k.taped y.size]
  exact (x.level g same c lab (transport_alt _ u.alt) gr R Z).1

end NR53.Repair.Actual.Middle
