import NR15.Tier.ArFinal
import NR15.Cone.Warm
import NR15.Reed.Apply
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle NR53.Repair.Actual.Forest
variable [NeZero n] {N H Q : ℕ} {mask : Mem Bool} {grid : Grid F}
  {D : Postorder.Split.Table} {p₀ : Mem ℕ}

def physical (n : ℕ) (x : Tableau F) (f : Replace.Packet F) : Replace.Packet F :=
  (f.1,(n,f.2.1.2),(press n x f).2.1.2.2)

def Copy (n : ℕ) (x : Tableau F) (f : Replace.Packet F) :=
  ∀ k < f.1, ∀ i : Fin n, f.2.2 k i.val = (press n x f).2.1.2.2 k i.val

theorem Copy.eq_col (u : Copy n x f) (k : ℕ) :
    (orderTag n (boundPacket n f)).col k = (orderTag n (physical n x f)).col k := by
  funext i
  change rectangle f.1 n f.2.2 k i.val = rectangle f.1 n (press n x f).2.1.2.2 k i.val
  rcases lt_or_ge k f.1 with h|h
  · rw [rectangle_in _ h i.isLt,rectangle_in _ h i.isLt,u _ h i]
  simp only [rectangle,tab_out _ _ h]

theorem Copy.known (u : Copy n x f) :
    (orderTag n (boundPacket n f)).Known = (orderTag n (physical n x f)).Known := by
  funext k Z π p s t i v A
  apply propext
  constructor
  · intro y
    exact ⟨y.valid,y.area,y.time,y.base,y.pin,(u.eq_col _).symm.trans y.row⟩
  · intro y
    exact ⟨y.valid,y.area,y.time,y.base,y.pin,(u.eq_col _).trans y.row⟩

theorem Copy.charged (u : Copy n x f) (μ : Fin n → Prop) :
    Shoal.charged (physical n x f) μ = Shoal.charged f μ := by
  have h : Reel.step n (physical n x f) = Reel.step n (boundPacket n f) := by
    funext k
    unfold Reel.step Old.delta
    rw [u.eq_col]
    rfl
  unfold Shoal.charged Reel.marked
  rw [h]
  rfl

theorem Copy.given (u : Copy n x f)
    (v : Hull.Given n d N H Q (boundPacket n f) D p₀ μ mask) :
    Hull.Given n d N H Q (physical n x f) D p₀ μ mask := by
  obtain ⟨α,π,p,s,T,B,Z,k,j,a,b,c⟩ := v.witness
  rw [u.known] at k
  refine ⟨⟨v.positive,v.rows,v.rank,v.tall,v.cols,v.count,v.length⟩,
    ⟨rfl,v.sound.blocks,?_⟩,v.bits,v.depth,α,π,p,s,T,B,Z,k,j,a,b,c⟩
  intro k t o l a i h r e
  apply v.sound.tracks k t o l a i h r
  change f.2.2 o i ≠ 0
  rw [u o (a.trans_le (v.sound.blocks.upper t)) ⟨i,h⟩]
  exact e


end NR15.Cone
