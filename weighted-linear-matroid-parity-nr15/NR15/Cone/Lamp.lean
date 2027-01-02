import NR15.Cone.Physical
import NR15.Cone.Warm
import NR15.Arch.Deliver
import NR15.Tier.SgFinal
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


open NR53.Repair.Actual.Middle
variable [NeZero n] [NeZero m] {a₁ : Layout p T m}
  {C U : Matrix (Fin n) (Fin n) F}
  {V : Matrix (Fin m) (Fin m) F} {R₁ : Grid F × Grid F}

variable {N H Q : ℕ} {mask : Mem Bool} {grid : Grid F}
open NR53.Skew

def front (n d : ℕ) (g : Grid F) := (
  rectangle d n (fun i j => g (i+1) (j+1)),
  rectangle n d (fun i j => g (j+1) (i+1)))

theorem twin {c₁ : Fin n → F} (b : Uncut.Depicts d C c₁ grid) :
    Handoff.Twin d n C (front n d grid) := by
  constructor
  · intro i j l k
    exact (rectangle_in (fun i j => grid (i+1) (j+1)) l k).trans (b.value i j l)
  intro i j l k
  exact (rectangle_in (fun i j => grid (j+1) (i+1)) l k).trans (b.value j i k)

def sentRows (n d H : ℕ) (x : Tableau F) (f : Replace.Packet F) (mask : Mem Bool) (grid : Grid F) :=
  Hull.response n d H (physical n x f) (press n x f).2.2.1 (press n x f).2.2.2 mask true (front n d grid)

structure Lamps (n d N H Q : ℕ) [NeZero n] (x : Tableau F) (f : Replace.Packet F)
    (μ : Fin n → Prop) (mask : Mem Bool) (grid : Grid F) : Prop where
  given : Hull.Given n d N H Q (boundPacket n f) (press n x f).2.2.1 (press n x f).2.2.2 μ mask
  copy : Copy n x f
  rows : ∃ C c, Uncut.Depicts d C c grid ∧ readable n x = Uncut.change C (Old.basis n f f.1)

theorem Lamps.rowsSent (a : Lamps n d N H Q x f μ mask grid) :
    ∃ C : Matrix (Fin n) (Fin n) F, Handoff.Twin d n C (sentRows n d H x f mask grid) ∧
      readable n x = Repair.transport (Reel.uncharged f μ f.1) C := by
  obtain ⟨K,c,b,v⟩ := a.rows
  have z := a.given.ordered
  have y : Reel.Orderly n f := ⟨z.localAt,z.monotone,z.unit⟩
  have w := (a.copy.given a.given).apply true (twin b)
  rw [a.copy.charged] at w
  exact ⟨_,w,Reed.split (μ:=μ) y v⟩

theorem protects (b : Archived a α q x θ f) (j : Selection p) (t : Selection r) :
    ∃ Z, Repair.Actual.Forest.Block Z (Reel.uncharged f (touch a j) f.1) ∧
      Z ⊆ Set.range a.leg ∧ (∀ i ∈ Z, i ∉ (a.used j t).reverse) := by
  obtain ⟨_,_,_,l,_⟩ := b.stored
  have u := l.taped.span
  rw [Nat.zero_add,← b.length] at u
  refine ⟨{i | i ∈ α.zone ∧ ¬touch a j i},Reed.fixed (Reel.orderly l.taped b.length)
    (fun k p z i m => ⟨u.inside k (Nat.zero_le _) p _ m,fun e => z ⟨i,m,e⟩⟩)
    le_rfl,fun _ v => b.sites.zone ▸ v.1,?_⟩
  intro i z
  rw [List.mem_reverse,Layout.used,List.mem_append,a.single]
  rintro (h|⟨j,_,k⟩)
  · exact z.2 h
  have y := z.1
  rw [b.sites.zone] at y
  obtain ⟨u',p⟩ := y
  exact a.apart _ _ (p.trans k.symm)


end NR15.Cone
