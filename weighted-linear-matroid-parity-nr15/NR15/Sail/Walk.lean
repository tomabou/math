import NR15.Sail.Extend
import NR53.TieLabMidClockMeasure
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sail

open NR53 NR53.Front NR53.Phys NR53.Repair NR53.Wedge NR53.Skew NR53.Skew.Hubs
open NR15.Ridge NR15.Mouth NR15.Descent NR15.Handoff Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n b d h k l H N R t u : ℕ}
  {p : Scale} {S E C U V : Set (Fin n)} {i j m : Fin n}
  {a a₀ a₁ a₂ : Deck F n} {f : Mem Bool} {z z' : Cabinet F}
  {g g' : Fin n → Fin n} {χ : Fin n → Bool} {L L₁ L₂ : List (Stroke F n)}
  {Y : Type} {q : Fin n → Y} {G D : Matrix (Fin n) (Fin n) F}
  {X₀ K : Type} [Fintype X₀] [Fintype K] {B : Family F (Fin n) X₀} {A : Hubs B K}
  {P : K → FamilyOut F (Fin n)} {w : Look A z P} {e : Stroke F n}
  {π σ : Fin n → ℤ}
variable {δ μ : Fin n → ℕ} {φ : Set (Fin n) → ℕ}
variable {zs : List (Cabinet F)} {v : Grid F} {G₀ G₁ G₂ : Matrix (Fin n) (Fin n) F}
open NR15.Bank
variable {X : Type} {g₀ : Actual.Middle.Target F X n} {r : Actual.Middle.Layer F n}
  {pg : Bank.Page} {o : ℕ} {b₀ b₁ b₂ : Bank.New F n} {m₀ : Mem ℕ}
  {u₀ u₁ u₂ : Bank.Old F n} {v' : Grid F} {J : Matrix (Fin n) (Fin n) F}
  {M O : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {x : Meter.Source F n} {book : Mem Bank.Page} {k₁ k₂ t₁ t₂ d₁ d₂ j₀ j₁ j₂ j₃ : ℕ}
  {g₁ : Mem ℕ} {E₁ E₂ S₁ S₂ : Set (Fin n)}
variable {s : Chain.Strip} {strips : Mem Chain.Strip} {miss : List (Fin n) → ℕ}
  {fee : ℕ}
open NR15.Balance
variable {Z : List (Fin n)}


variable {u₃ : ℕ} {zs' : List (Cabinet F)}

theorem walk (a : Dawn.Foot q f z z' G D zs) (v : Stacked A z P) :
    Front.Walk A z P z' := by
  induction a generalizing X₀ K B A P with
  | stop _ e => exact .stop v e
  | step w _ _ ih =>
    obtain ⟨w'⟩ := v.inspect w.positive
    exact .step w' (ih w'.next)

theorem measure (a : Dawn.Foot q f z z' G D zs) (v : Actual.Middle.Measured n k z) :
    Actual.Middle.Measured n (k+1) z' := by
  cases a with
  | stop r e => exact v.walk (.stop r.stacked e)
  | step w _ m => exact v.walk (.step w (walk m w.next))

theorem outcome (a : Outcome g₀ r u₁ u₀ b₀ pg J M O G z v v' zs L)
    (h : Actual.Middle.Measured n k b₀.state) :
    Actual.Middle.Measured n (k+1) z := by
  obtain ⟨_,m,rfl⟩ := a.motion
  have t := measure m (k:=k) ⟨h.order,h.sums,h.depth,h.runs⟩
  exact ⟨t.order,t.sums,t.depth,t.runs⟩

theorem receipt (a : Receipt g₀ r u₁ u₀ b₀ b₁ pg G m₀ L u)
    (h : Actual.Middle.Measured n k b₀.state) :
    Actual.Middle.Measured n (k+1) b₁.state := by
  obtain ⟨_,_,_,_,_,_,_,m,rfl,_,_⟩ := a
  exact outcome m h



open NR53.Repair.Actual.Middle

theorem mono (e : Measured n k z) (r : k ≤ t) : Measured n t z :=
  ⟨e.order,e.sums,fun i => (e.depth i).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ r) _),
   e.runs.trans (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ r) _))⟩

theorem process (q : Chain.Process g₀ book d k o u₁ u₀ S E t b₀ b₁ m₀ L G u)
    (e : Measured n l b₀.state) : Measured n (l+k) b₁.state := by
  induction q generalizing l with
  | single _ _ _ _ w => exact receipt w e
  | pair _ y _ _ _ ih₁ ih₂ => exact mono (ih₂ (ih₁ e)) (by omega)

theorem round (q : Ascent.Round x g₀ s u₁ u₀ i t b₀ b₁ L u)
    (e : Measured n l b₀.state) : Measured n (l+t) b₁.state := by
  obtain ⟨_,_,_,_,_,a,_,w⟩ := q.data
  exact mono (process w e) (Nat.add_le_add_left a.path.time _)

theorem fold (a : Ascent.Rise x g₀ strips d u₁ u₀ k t b₀ b₁ L u fee miss)
    (e : Measured n 0 b₀.state) : Measured n t b₁.state := by
  induction a with
  | nil => exact e
  | cons _ q ih => exact mono (round q (ih e)) (by omega)


end NR15.Sail
