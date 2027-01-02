import NR15.Tier.WePrice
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


open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
variable {O : Form F (Fin n → F)} {op : Sparse.Diagonal F}
  {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}


variable {budget init σ : Fin n → ℤ} {file₀ : Refill.File F}
open NR15.Radius


theorem initial_total [NeZero n] {w₁ : Fin p → ℤ}
    (q : (Repair.printed z).1.1 = n) (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (c : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x))
    (t : BoardReady τ A w₁ L J l s α Q B)
    (l₀ : s.start.2 = (prior n z x).1.2)
    (l₁ : s.tape = Retie.next n (prior n z x).2 (prior n z x).1.2) :
    (∑ i, evalAt n z.1.1.1.2 i) = ∑ i, Q i := by
  obtain ⟨γ,i⟩ := detach q e u c f j r₀
  obtain ⟨_,⟨β,m⟩,_⟩ := strip i h tw
  have k := keyed m.tags e
  obtain ⟨V,R,D,z₀,_⟩ := normalize m tw k
  have g := t.tape
  rw [l₁] at g
  have y := replay_eq g z₀ l₀ (t.sites.zone.trans m.sites.zone.symm)
  rw [y]
  exact import_sum m z₀

end NR53.Repair.Actual.Middle
