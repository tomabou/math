import NR15.Tier.UfRenew
import NR53.TieLabMidDispatch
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


theorem BoardReady.smooth [NeZero n] (t : BoardReady τ A (s.oldCost p c) L J l s α Q B)
    (u : Review.Ready s.run) : Raise.Smooth s := by
  refine ⟨allow u t.rows,?_⟩
  intro i h
  have e : s.run.width = n := t.width
  let x : Fin n := ⟨i,h.trans_eq e⟩
  change (s.input.fill s.pairs).2.2 x.val ≤ s.input.fees x.val + 8
  rw [t.count]
  exact Raise.small_increase t.holds.names _


def hot_workplace (solver : Sparse.Input F → Sparse.Stage F) (n : ℕ)
    (z : Cabinet F) (x : Tableau F) (s : Raise.Batch F) (labels : Mem ℕ) (R : ℕ) (Z : Grid F) :=
  retake n (supplement z R Z) x s.rows (s.changes solver) (Review.hot_output solver s.run).2.2 labels R

set_option maxHeartbeats 900000 in
theorem Lower.hot_result [NeZero n] (b : Lower τ A c L J l z x s K M)
    (q : (Repair.printed z).1.1 = n) (a : (Repair.printed z).1.2 = s.rows)
    (d₀ : s.rows ≤ n) (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x))
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : HotSolves solver) :
    Duty n z x s (s.changes solver) ∧ Raise.Smooth s ∧ 
      ∃ ν G D, Targeted τ A c L J l s (s.changes solver) ν ∧
        Refreshed τ ν z K (Old.basis n (prior n z x).2 (prior n z x).2.1)
          s (s.changes solver) G D labels ∧
        (∀ i, Line (Review.hot_output solver s.run).2.2 G i) ∧
        Internal (currentPin n z) D ∧
        ∀ R Z, let y := hot_workplace solver n z x s labels R Z
          Corrected (destination ν s (s.changes solver)) (currentPin n z) (evalAt n z.1.1.1.2)
            (piles n z) K D y ∧ Rows (Transit.axisRow n Z) R D y.1 := by
  obtain ⟨α,Q,B,D,h₀,k⟩ := b.board
  have side : shade n z = rowBits n s.rows := by rw [row_bits,a]
  obtain ⟨w₀,y⟩ := k.hot_revised u t f d₀ side lab h₀ m b.small issuer g
  obtain ⟨ν,G,D₀,p₀,lines⟩ := y.result
  rw [← before_change q e u t f j r₀ h tw] at p₀
  have r₁ := incoming_correct q b.reader e u t f j r₀ h tw
  obtain ⟨_,_,_,_,_,_,_,o⟩ := h₀.hot_renewed m b.small issuer g
  have ready : Review.Ready s.run := ⟨r,p,n,inferInstance,S,_,α,_,_,h₀.prepared m b.small⟩
  have tint : shades n (s.changes solver).1 = shades n x :=
    congrArg Branched.signs (y.tint.trans j.symm)
  refine ⟨⟨b.reader,ready,p₀.short,y.count,y.pages⟩,h₀.smooth ready,ν,G,D₀,
    ⟨w₀,?_,p₀.place,p₀.charged⟩,p₀,lines,(p₀.option 0 (fun _ _ => 0)).localD,?_⟩
  · rwa [tint]
  intro R Z
  have new : Refreshed τ ν (supplement z R Z) K
      (Old.basis n (prior n z x).2 (prior n z x).2.1) s (s.changes solver) G D₀ labels :=
    ⟨p₀.place,p₀.charged,p₀.short,p₀.newBasis,p₀.option⟩
  exact new.retaken (x:=x) (R:=R) lines r₁ o.outgoing

set_option maxHeartbeats 900000 in
theorem Lower.hot_retaken [NeZero n] (b : Lower τ A c L J l z x s K M)
    (q : (Repair.printed z).1.1 = n) (a : (Repair.printed z).1.2 = s.rows)
    (d₀ : s.rows ≤ n) (e : Proper n z)
    (u : Roots (Recording.label τ) (currentPin n z) (shade n z)
      (evalAt n z.1.1.1.2) (piles n z) K M)
    (t : Separate (Set.range (Branched.layout τ).leg) (currentPin n z) (piles n z))
    (f : leafValues n x = leafPrice n z) (j : readColors n x = shade n z)
    (r₀ : readable n x = Uncut.change K M)
    (h : Holds A w L J S (Branched.layout τ) d v l x)
    (tw : Branched.Twin (Branched.layout τ) (shades n x))
    (lab : ∀ i, labels i.val = (Recording.label τ i).val)
    (m : Observe J (chosen p s.input.old) (chosen p s.input.next))
    (issuer : Issuer F) (g : HotSolves solver) (R : ℕ) (Z : Grid F) :
    let y := hot_workplace solver n z x s labels R Z
    Duty n z x s (s.changes solver) ∧
      ∃ ν D, Targeted τ A c L J l s (s.changes solver) ν ∧
        Corrected (destination ν s (s.changes solver)) (currentPin n z) (evalAt n z.1.1.1.2)
          (piles n z) K D y ∧ Rows (Transit.axisRow n Z) R D y.1 := by
  obtain ⟨duty,_,ν,_,D,tg,_,_,_,corr⟩ :=
    b.hot_result q a d₀ e u t f j r₀ h tw lab m issuer g
  exact ⟨duty,ν,D,tg,corr R Z⟩

end NR53.Repair.Actual.Middle
