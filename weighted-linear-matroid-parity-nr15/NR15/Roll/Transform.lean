import NR15.Roll.Together
import NR15.Roll.LowPay
import NR15.Roll.Extra
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Shell

open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut
variable {x : Wave F} {V₀ : Mem (Pile F)} {Z₀ : List (Fin x.width)} {b₀ : Mem Bool}

open NR15.Root.Needles
variable {L : Hull.Layers} {M : ℕ}
local notation "χ₀" => Bands.colors n b₀
local notation "low₀" => Slice.heavy n κ b₀ (sort N H a)
local notation "high₀" => Slice.heavy n κ b₀ (sort N H b)
local notation "mid₀" => fun k => low₀ k ∧ ¬ high₀ k
local notation "zone" => Old.area n κ
local notation "sizeAt" => fun t => Finset.card (Bands.rows (χ₀) (zone t))
local notation "tip₀" => Hull.stop L
local notation "index₀" => Hull.block L

variable {V₁ : Grid F}
local notation "lit₀" => tags (scaleAt n κ b₀ D (sort N H a))
local notation "lit₁" => tags (scaleAt n κ b₀ D (sort N H b))
local notation "dusk" => overOnly (Prod.fst κ) (lit₀) (lit₁)

variable {a₀ : ι → Replace.Packet F} {f : ι → Postorder.Split.Table} {p : ι → Mem ℕ}
  {n₀ N₀ H₀ k₀ h₀ M₀ : ι → ℕ} {l₀ m₀ : ι → Mem Bool}


open NR15.Root.Carve
variable {q₁ : ℕ} {q₀ : ι → ℕ}

variable {C : Fin n → Finset ℕ}
local notation "stub" => lowPacket n N H a κ D p₀ b₀
local notation "shelf₁" => blocks n N H a b M κ D p₀ b₀ 64 q₁ V₁
local notation "allOps" => Filtered.chain (Reel.step n κ) (fun _ => True) (Prod.fst κ)


def Ready (n N H a b M q : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b₀ : Mem Bool) (V : Grid F) : Prop :=
  ∃ (_ : NeZero n) (C : Fin n → Finset ℕ), Permit n N H a b M κ D p₀ b₀ ∧
    4*a+14 ≤ H ∧ q ≤ 64*n ∧ q ≤ H*H ∧
    Scatter.Fence κ C (M*M+1) ∧ Scatter.Covered C q V

def rollTime (δ : ℝ) (N H M : ℕ) : ℝ := Slice.price δ N H M + extra N H M

omit [NeZero n]
namespace Ready
variable (v : Ready n N H a b M q₁ κ D p₀ b₀ V₁)
include v

theorem qualified : Qualified n N H a b M κ D p₀ b₀ := by
  obtain ⟨i,_,y,_⟩ := v
  exact ⟨i,y⟩

theorem time (e : 0 < δ) :
    1 ≤ Slice.price δ N H M ∧ (extra N H M:ℝ) ≤ rollTime δ N H M := by
  have y := v.qualified.exact
  have f : 1 ≤ Slice.price δ N H M := (y.estimate δ 0).high.one.trans
    (le_add_of_nonneg_right (zero_le_one.trans (y.valid.costly e.le).1))
  exact ⟨f,le_add_of_nonneg_left (zero_le_one.trans f)⟩

theorem full : Scatter.Sound n q₁ (M*M+1) (4*a+24) (stub) (shelf₁) ∧
    (stub).1*(n+q₁+1)+n*(4*a+24)*(M*M+1+1) ≤ extra N H M ∧
    q₁ ≤ H*H ∧ (n ≤ extra N H M ∧ q₁ ≤ extra N H M ∧ n*q₁ ≤ extra N H M) := by
  obtain ⟨i,C,y,h,c,r,u,z⟩ := v
  exact ⟨y.sound h c r u z,y.small h r,r,y.room_rect r⟩

end Ready

theorem paid_transform (δ₀ : 0 < δ) (V : ι → Grid F)
    (v : ∀ i, Ready (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (q₀ i) (a₀ i) (f i) (p i) (l₀ i) (V i)) :
    Paid F (fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
      (V i),k₀ i,q₀ i)) (fun i => transform (n₀ i) (N₀ i) (H₀ i) (k₀ i) (h₀ i) (M₀ i) (q₀ i) (a₀ i)
        (f i) (p i) (l₀ i) (V i)) (fun i => rollTime δ (N₀ i) (H₀ i) (M₀ i)) := by
  let A := fun i => (onlyTicket (n₀ i) (N₀ i) (H₀ i) (h₀ i) (M₀ i) (a₀ i) (f i) (p i) (l₀ i)
    (V i),k₀ i,q₀ i)
  let T := fun i => rollTime δ (N₀ i) (H₀ i) (M₀ i)
  have w (i) := (v i).full
  have e (i) := (v i).time δ₀
  have s (i) : Slice.price δ (N₀ i) (H₀ i) (M₀ i) ≤ T i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have b : Budget T := fun i => (e i).1.trans (s i)
  have x := Paid.input (F:=F) (a:=A) (T:=T)
  have y := (x.fst.pair x.snd.fst).seq ((paid_lowPacket δ₀ (fun i => (v i).qualified) V).mono s)
  have L := paid_blocks δ₀ (fun i => (v i).qualified) b s 64 V q₀ (fun i => (w i).2.2.1)
    (fun i => by
      obtain ⟨l,r,c⟩ := (w i).2.2.2
      refine ⟨(Nat.cast_le.mpr l).trans (e i).2,(Nat.cast_le.mpr r).trans (e i).2,?_⟩
      rw [← Nat.cast_mul]
      exact (Nat.cast_le.mpr c).trans (e i).2)
  exact ((x.fst.fst.fst.fst.pair x.snd.snd).pair (y.pair L)).seq
    (Scatter.paid_all (fun i => (w i).1) b (fun i => (Nat.cast_le.mpr (w i).2.1).trans (e i).2))


end NR15.Root.Shell
