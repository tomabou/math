import NR15.Shoal.Level
import NR15.Tier.WeAfter
import NR15.Tier.WePush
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



structure MarkedUpdate [NeZero n] (τ ν : Reprice.Task (Ordinary.Name p S) n) (z : Cabinet F)
    (K : Matrix (Fin n) (Fin n) F) (s : Raise.Batch F) (out : Raise.Done F)
    (G D : Matrix (Fin n) (Fin n) F) (labels : Mem ℕ) : Prop where
  move : BasisMove (Branched.layout τ) G
  stable : ∀ i ∉ Set.range (Branched.layout τ).leg, s.run.start n i = out.1.2 i.val
  level : ∀ R Z, let a₀ := discharge n s.rows labels out R Z
    Levelled ν (currentPin n z) a₀.1 a₀.2 (transport D K) (Old.basis n out.2.1 out.2.1.1)

set_option maxHeartbeats 1600000 in
theorem Sliced.marked_revised [NeZero n] (e : Sliced τ z K M x s α Q B D)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Restart.realm τ) (currentPin n z) (piles n z))
    (l₀ : leafValues n x = leafPrice n z) (d₀ : s.rows ≤ n)
    (v : shade n z = rowBits n s.rows)
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (h : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (r₀ : exposedPairs s (Branched.layout τ)) (issuer : Issuer F) (g : HotSolves solver)
    (sum : (∑ i, evalAt n z.1.1.1.2 i) = ∑ i, Q i) :
    Holds A (s.newCost p c) L J S (Branched.layout τ) s.rows s.input.1 l (s.changes solver).1 ∧
    Revised τ z K (Gauge.relabel M (changeOf τ x (slips z))) s (s.changes solver)
      (Review.hot_output solver s.run).2.2 labels ∧
    ∃ ν G D₀, Refreshed τ ν z K (Gauge.relabel M (changeOf τ x (slips z))) s (s.changes solver) G D₀ labels ∧
      (∀ i, Line (Review.hot_output solver s.run).2.2 G i) ∧
      MarkedUpdate τ ν z K s (s.changes solver) G D₀ labels ∧
      ∀ R Z, let y := discharge n s.rows labels (s.changes solver) R Z
             ReverseAt s (currentPin n z) (evalAt n z.1.1.1.2) (evalAt n y.1.1.1.1.2) D₀ := by
  obtain ⟨w,β,P,A₁,G,C,O,y,t₀⟩ := h.window_renewed m r₀ issuer g e.keyed
  obtain ⟨ν,e₀,h₀⟩ := make_toll w.cost u (fun _ a => y.off_value e h.sites u t l₀ a)
  obtain ⟨μ,a,b⟩ := toll_names e₀ h₀
  obtain ⟨_,z₀⟩ := e.linked h y
  have x₀ := posted_direct w ((e.tint y).trans v)
  have k := z₀.refresh y.joined.sites u t a b lab d₀ y.sound x₀ v (e.time_new y)
  have q := z₀.end_fee (s:=s) y.joined.sites u t a b lab d₀ y.sound x₀ v
  refine ⟨w,⟨y.count,y.pages,e.tint y,μ,G,C*D,k,y.joined.rows⟩,μ,G,C*D,k,y.joined.rows,
    ⟨y.joined.motion.gauge,?_,z₀.at_level (s:=s) y.joined.sites u t a b lab d₀ y.sound x₀ v⟩,?_⟩
  · intro i e₁
    have e₂ : i ∉ α.zone := by rw [h.sites.zone];exact e₁
    exact (h.fixed i e₂).symm.trans (y.stable i e₂)
  intro R Z
  dsimp only
  rw [q]
  exact ReverseAt.before t₀ e.basis.keep e.localD sum

end NR53.Repair.Actual.Middle
