import NR15.Laurel.Shade
import NR15.Cedar.Unique
import NR15.Laurel.Run
import NR53.TieLabEconomyDirectory
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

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
variable [NeZero n] {θ : Bool} {I : Set ℕ} {β : Spin.Structure (Fin n)} {X : Tableau F}
open NR15.Cedar

theorem painted (b : Archived a α q x θ t) :
    Paint (proxy x t) (Branched.signs fun i : Fin n => x.1.2.1 i.val) := by
  obtain ⟨_,_,_,e,_⟩ := b.stored
  intro k d
  exact (dye (x:=proxy x t) (k:=k) e.taped (Nat.zero_le _)
    (by rw [Nat.zero_add,← b.length]; exact d)).2

theorem signs_same {a b : Bool} (e : (if a then (1:ℤ) else -1) = (if b then 1 else -1)) :
    a = b := by
  cases a <;> cases b <;> simp_all

theorem unique_color {x y : Refill.File F} {σ : Session F (Fin n)} {lit : Mem Bool}
    (r : Run x y σ) (b : Forest.Economy n lit x.tape)
    (c : ∀ i < x.count, lit (pivot n y i).val = lit (pivot n x i).val) :
    Cedar.Distinct n y.tape := by
  have z (i : ℕ) (d : i < x.count) : lit (y.flags i).1 = lit (x.flags i).1 := by
    rw [(r.laws i d).pin,(r.fresh i d).pin,c i d]
  intro k d l e m f
  have u := (show k < y.count from d).trans_eq r.count.symm
  have v := (show l < y.count from e).trans_eq r.count.symm
  change arm n y k = arm n y l at m
  change (y.flags k).1 = (y.flags l).1 at f
  rw [r.group k u,r.group l v] at m
  have h : lit (x.flags k).1 = lit (x.flags l).1 := by rw [← z k u,← z l v,f]
  rcases lt_trichotomy k l with t|t|t
  · exact (b.distinct k l t v m h).elim
  · exact t
  exact (b.distinct l k t u m.symm h.symm).elim


end NR15.Laurel
