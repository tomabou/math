import NR15.Tier.XcMount
import NR15.Tier.XcTick
import NR15.Tier.XbStream
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}

variable {root' : Fin n → Fin n} {z' : Cabinet F} {y' : Refill.File F}
  {c' : Fin n → Bool} {u₁ : Route F n Y'}
local notation "S" => route root' y' F₀


structure WitnessAt (u : Route F n Y) (v : Route F n Y') (i : Fin n) (k o : ℕ) : Prop where
  zone : u.zone k = v.zone o
  top : u.top k = v.top o
  start : u.tall k i = v.tall o i
  col : u.col k i = v.col o i

structure ViewOf (root : Fin n → Fin n) (y : Refill.File F) (H₀ : Form F (Fin n → F))
    (color : Fin n → Bool) (z : Cabinet F) : Prop extends Mounted n y z where
  run : RunsTo (route root y H₀) color y.count
  names : ∀ k < y.count, (y.flags k).1 = (Old.pin n y.tape k).val

variable {d : ℤ}

theorem ViewOf.frame (a : ViewOf root y H₀ color z)
    (e : k < y.count) (x : Age (R) i k h) :
    let b := level y (k+1) i
    Tick (piles n z i) b h ∧
      pointed z i.val b = ((R).top k).val ∧
      (Watch.bottom (piles n z i) b : ℤ) = (R).tall k i ∧
      ((piles n z i).2.2 (b-1)).2.2.1 = (R).col k i := by
  have s := stage (y:=y) x.live e
  rw [a.stack]
  dsimp only
  refine ⟨occurrence x e,?_,?_,?_⟩
  · rw [a.name,pointer_at (y:=y) x.live e]
    exact a.names k e
  · rw [s.1]
    exact tall_size
  rw [s.2.2]
  exact charge_eq e (a.names k e)

theorem ViewOf.picture (a : ViewOf root y H₀ color z)
    (b : ViewOf root' y' F₀ c' z') (p : Paths n z z' i d)
    (e : k < y.count) (x : Age (R) i k h)
    (g : h + d < (S).tall y'.count i) :
    ∃ o < y'.count, Age (S) i o h ∧ WitnessAt (R) (S) i k o := by
  obtain ⟨o,f,t⟩ := Age.exists x.nonneg (lt_of_le_of_lt (le_add_of_nonneg_right p.pos) g)
  refine ⟨o,f,t,?_⟩
  have u := a.frame e x
  have v := b.frame f t
  have q : h + d < Repair.length (piles n z' i) := by
    rw [b.stack,tall_size (root:=root') (H₀:=F₀)]
    exact g
  have r := p.tick _ _ u.1 q
  have s := p.save _ u.1.range (by have := u.1.lo;omega)
  have l := p.synced _ _ u.1 q
  have w := Tick.unique r.1 v.1
  refine ⟨?_,?_,?_,?_⟩
  · ext j
    change j ∈ Old.area n y.tape k ↔ j ∈ Old.area n y'.tape o
    rw [a.support a.run e x.live,b.support b.run f t.live,← w]
    exact exists_congr (fun l' => and_congr_right (fun _ => l _ _))
  · apply Fin.ext
    rw [← u.2.1,← v.2.1,← w]
    exact r.2
  · rw [← u.2.2.1,← v.2.2.1,← w,s.level]
  rw [← u.2.2.2,← v.2.2.2,← w]
  exact congrArg (fun c : ℕ × ℕ × F => c.2.2)
    (s.cores _ (Nat.sub_lt u.1.base Nat.one_pos))

end NR15.Radius
