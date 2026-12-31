import NR53.TieLabMidChallengeResult
import NR53.OrientKeep

/-! Copy the stored pair flags through the two label maps of an arbitrary posted file. -/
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
variable {c : Fin p → ℤ} {solver : Sparse.Input F → Sparse.Stage F}
  {op : Sparse.Diagonal F} {T : ℕ} {a₀ : Pencil F} {Y₀ : Atlas F}
variable {U H₀ : Type} [Fintype U]
  {F₀ : Family F (Fin n) U} {R₀ : Hubs F₀ H₀}
  {P₀ : H₀ → FamilyOut F (Fin n)} {f : Fin n → Prop}
  {m : Fin n → Fin n} {g₀ : ↥S → Fin n} {b : Depot F}
variable {issuer : Issuer F} {d₀ : Packing.IndexStack F}

theorem through_post (o : Branched.Filed τ C π b) (ink : Restart.Oriented J v x)
    (loc : Branched.Names (Branched.layout τ) v) (mask : Branched.Masks l J S)
    (g : readColors n out.1 = readColors n x) :
    let Y := Branched.sheet r p b v l l x
    Restart.Oriented J (Feed.result Y out).1.2.2 (Feed.result Y out).1.2.1 := by
  intro Y
  have f := Restart.locates (y:=Branched.transition (Restart.normInput Y)) o
    loc mask (Subset.refl _)
  have u : Restart.Oriented J v out.1 := by
    intro i
    have j := ink i
    rw [loc.tip] at j ⊢
    have t₀ := congrFun g ((Branched.layout τ).leg (i,false))
    unfold readColors at t₀
    rwa [t₀]
  exact fun i => Restart.Locates.side (X:=Feed.receive Y out) f u i

/-! Transport the marked pair side through the actual repricing and subsequent relabeling. -/
set_option maxHeartbeats 700000 in
theorem Challenge.keeps_orientation [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (o : Branched.Filed τ C π b) (ink : Restart.Oriented J v x)
    (solver : Sparse.Input F → Sparse.Stage F) :
    let a₀ := Pencil.passes z T T
    let s := batch n d p cap v old newer a₀.cabinet x
    let y := restoration solver n a₀ x s labels T
    let w := pressed n y.1 y.2
    let Y := Branched.sheet r p b v l l x
    Restart.Oriented J (Feed.result Y w).1.2.2 (Feed.result Y w).1.2.1 := by
  intro a₀ s y w Y
  have g := e.side
  rw [row_bits,e.rows] at g
  have h : readColors n w.1 = readColors n x := (e.tint solver).trans g.symm
  exact through_post (out:=w) o ink e.holds.names e.holds.mask h

/-! Use the actual stack and addresses to preserve pair orientation. -/
set_option maxHeartbeats 560000 in
theorem repost_keeps [NeZero b.1.1.1.1.1]
    (a : Branched.Full A (markedCost c (chosen p old)) L J S l (b,x,v) d₀)
    (o : anchored b) (t : Rounds.Summed b)
    (obs : Observe J (chosen p old) (chosen p newer))
    (u : Aware (S:=S) p b v old newer T cap)
    (ink : Restart.Oriented J v x) (solver : Sparse.Input F → Sparse.Stage F) :
    let w := report solver r p T cap old newer b v l x
    let Y := Branched.sheet r p b v l l x
    Restart.Oriented J (Feed.result Y w).1.2.2 (Feed.result Y w).1.2.1 := by
  obtain ⟨n,τ,C,s,h,f,_,m⟩ := a.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a.ready
  have e₀ := h.filed.length
  have e₁ := k.length
  subst n
  subst N
  obtain ⟨K,M,j,_⟩ := from_source h k f m a.split o
    (fun i => t _ i.isLt) obs (u _ f.names)
  exact j.keeps_orientation h.filed ink solver

end NR53.Repair.Actual.Middle
