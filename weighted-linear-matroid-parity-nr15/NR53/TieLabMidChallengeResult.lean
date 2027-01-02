import NR53.TieLabMidWitness
import NR53.TieLabMidReaderRooms

/-! The final seat map is certified independently of all deferred trial calculations. -/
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

structure Certified (n d T : ℕ) (z : Cabinet F) (x : Tableau F)
    (a₀ : Pencil F) (s : Raise.Batch F) (out : Raise.Done F)
    (y : Cabinet F × Tableau F) : Prop extends Ledger n T z x a₀ s out y where
  first : ReadShape n d a₀.cabinet x
  second : ReadShape n d y.1 y.2

theorem Receipt.post [NeZero n]
    (m : Receipt τ A (markedCost c (chosen p newer)) L J l v d (2*T) z' y)
    (o : Branched.Filed τ C π b)
    (k : Restart.Colors τ x)
    (e : readColors n x = rowBits n d) :
    ReaderReady n z' (prior n z' y).1 (prior n z' y).2 ∧
      Feed.Posted A (markedCost c (chosen p newer)) L J S l (Branched.sheet r p b v l l x)
        (pressed n z' y) n d := by
  obtain ⟨u,t,r₀⟩ := m.finished
  have h : Feed.Position (Branched.sheet r p b v l l x) (batch n d p 0 v newer newer z' y)
      (Branched.layout τ) :=
    Feed.position o m.holds.names m.holds.mask k (fun i => congrFun (m.tint.trans e.symm) i)
  exact ⟨r₀,h.post u t⟩

/-! Pass the restored terminal to the ordinary refill at the original layout. -/
set_option maxHeartbeats 350000 in
theorem Challenge.posted [NeZero n]
    (e : Challenge τ A c L J l v d old newer labels T cap z x K M)
    (u : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K)
    (o : Branched.Filed τ C π b)
    (k : Restart.Colors τ x) (issuer : Issuer F) (g : Solves solver) :
    let a₀ := Pencil.passes z T T
    let s := batch n d p cap v old newer a₀.cabinet x
    let y := restoration solver n a₀ x s labels T
    Certified n d T z x a₀ s (s.done solver) y ∧
      Feed.Posted A (markedCost c (chosen p newer)) L J S l (Branched.sheet r p b v l l x)
        (pressed n y.1 y.2) n d := by
  obtain ⟨h,t,r₀,m⟩ := e.returned u issuer g
  have w := e.side
  rw [row_bits,e.rows] at w
  have j := m.post o k w
  exact ⟨⟨⟨h,t,e.proper,r₀,m.measured,j.1⟩,e.readShape,m.readShape⟩,j.2⟩

/-! The concrete middle-band rescan, including its two stages of postorder. -/
def lowerBatch (p cap : ℕ) (old newer : Mem Bool)
    (b : Depot F) (v : Addr) (x : Tableau F) (a₀ : Pencil F) :=
  batch b.1.1.1.1.1 b.1.1.1.1.2 p cap v old newer a₀.cabinet x

def witnessed (solver : Sparse.Input F → Sparse.Stage F)
    (r p T cap : ℕ) (old newer : Mem Bool) (b : Depot F) (v : Addr)
    (l : Answer) (x : Tableau F) :=
  let z := start b 0
  let a₀ := Pencil.passes z T T
  let s := lowerBatch p cap old newer b v x a₀
  restoration solver b.1.1.1.1.1 a₀ x s (rootsOf r p b v l) T

def report (solver : Sparse.Input F → Sparse.Stage F)
    (r p T cap : ℕ) (old newer : Mem Bool) (b : Depot F) (v : Addr)
    (l : Answer) (x : Tableau F) :=
  let y := witnessed solver r p T cap old newer b v l x
  pressed b.1.1.1.1.1 y.1 y.2

def checkbook (solver : Sparse.Input F → Sparse.Stage F)
    (r p T cap : ℕ) (old newer : Mem Bool) (b : Depot F) (v : Addr)
    (l : Answer) (x : Tableau F) :=
  let z := start b 0
  let a₀ := Pencil.passes z T T
  let s := lowerBatch p cap old newer b v x a₀
  let y := witnessed solver r p T cap old newer b v l x
  Certified b.1.1.1.1.1 b.1.1.1.1.2 T z x a₀ s (s.done solver) y

/-! An ordinary input with visible changed marks gives the repaired sheet and the reader bounds. -/
def Aware {S : Selection r} (p : ℕ) (b : Depot F) (v : Addr)
    (old newer : Mem Bool) (T cap : ℕ) :=
  ∀ a : Layout p S b.1.1.1.1.1, Branched.Names a v →
    Sees (start b 0) a old newer T cap

set_option maxHeartbeats 460000 in
theorem repost [NeZero b.1.1.1.1.1]
    (a : Branched.Full A (markedCost c (chosen p old)) L J S l (b,x,v) d₀)
    (o : anchored b) (t : Rounds.Summed b)
    (obs : Observe J (chosen p old) (chosen p newer))
    (u : Aware (S:=S) p b v old newer T cap)
    (issuer : Issuer F) (g : Solves solver) :
    checkbook solver r p T cap old newer b v l x ∧
      Feed.Posted A (markedCost c (chosen p newer)) L J S l (Branched.sheet r p b v l l x)
        (report solver r p T cap old newer b v l x) b.1.1.1.1.1 b.1.1.1.1.2 := by
  obtain ⟨n,τ,C,s,h,f,_,m⟩ := a.shared
  obtain ⟨N,_,_,_,_,_,_,_,_,_,_,k⟩ := a.ready
  have e₀ := h.filed.length
  have e₁ := k.length
  subst n
  subst N
  obtain ⟨K,M,j,d⟩ := from_source h k f m a.split o
    (fun i => t _ i.isLt) obs (u _ f.names)
  exact j.posted d h.filed (Restart.colors k h.filed a.sparse m) issuer g

end NR53.Repair.Actual.Middle
