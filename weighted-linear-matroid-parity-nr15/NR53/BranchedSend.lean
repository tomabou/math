import NR53.BranchedMeasure
import NR53.BranchedCommit

/-! Doubling and bisection at the actual extremal width, with the same bound for common and special rules. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
section
open Front Forest Phase Locations Graph
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]
  {M : I → ℕ}
  {live : I → Mem Bool} {T : I → ℝ}

section

theorem paid_test {y : I → Plan} {l : I → Mem ℕ} (h : Budget T)
    (s : ∀ i, ((y i).2.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (y i,l i)) (fun i => test (y i) (l i)) T := by
  let a := fun i => (y i,l i)
  have u := Fixed.var (F:=F) (X:=Plan × Mem ℕ)
  have v := Fixed.var (F:=F) (X:=(Plan × Mem ℕ) × ℕ)
  have k := u.fst.snd.fst.fst
  have c := v.fst.fst.snd.snd.fst.get v.snd
  have p := (v.fst.snd.get v.snd).lt v.fst.fst.fst.fst
  have x := k.flagged (c.both p.neg) a h s
  have z := k.flagged (c.both p) a h s
  exact (Paid.input.fst.fst.snd.pair (x.pair z)).thenFixed
    (Fixed.left.branch Fixed.right.fst Fixed.right.snd.neg) h

def bill (z : Job F) := Doubling.price (work z) (extent z)

variable (z : I → Job F) (a : ∀ i, Bounded (z i))
include a

end

/-! The plan, the new price vector and the movement itself all fit in the adaptive budget. No cost is attached to mathematical witnesses. -/

end

/-! A complete numerical W.5 step from any state having maximal local widths. Uniqueness, termination, extent, exact output semantics and actual program cost are simultaneous. -/
section
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

abbrev Output (F : Type) := TreeData × Depot F × Front.Data F

structure Change (G : Locations m t.1 (count t+1)) (A : Mat F m p)
    (a : Mem ℤ) (J : Selection p) (S : Selection m) (key : Depot F)
    (y : Output F) : Prop where
  edges : y.1.1 = t.1
  size : y.2.1.1.1.1.1 = key.1.1.1.1
  shape : y.2.2.1 = key.1.1.1.1
  slots : y.2.1.1.2 = key.1.2
  decided : Instruction G A (fun i => a i.val) (readTree m t) J S (readTree m (t.1,y.1.2))
  valid : Feasible A (fun i => a i.val) (readTree m (t.1,y.1.2)) J S
  again : Ready A (fun i => a i.val) J S (readTree m (t.1,y.1.2)) y.2.1
  tight : Result A (fun i => a i.val) J S (readTree m (t.1,y.1.2)) y.2.2 key.1.2

variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
include b v
local notation "X" => request m p a t w
local notation "D" => readTree m t
local notation "W" => fun i : Fin p => a (Fin.val i)
local notation "Y" => planTo X M

local notation "Z" => ((X,key) : Job F)
variable (u : Ready A (fun i => a i.val) J S (readTree m t) key)
  (h : Feasible A (fun i => a i.val) (readTree m t) J S)
  (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
include u h lim

theorem changed : Change (t:=t) G A a J S key (send Z) := by
  have p := prepared b v u h lim
  obtain ⟨e,c⟩ := commitment b v u h lim
  refine ⟨rfl,?_,?_,rfl,e,c,p.moved c,p.result c⟩
  all_goals
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q⟩ := p
    exact (Front.walk (q.stacked (extent Z))).finished.2.2

end

end NR53.Branched
