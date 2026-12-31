import NR53.BranchedMeasure

/-! Commit the actual displacements from a clipped scan at the extremal width. The shift used to move the physical dictionary is valid even if some sites move less. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Forest
open Finset Phase Locations Graph
variable {F : Type} [Field F] [DecidableEq F] {m p n : ℕ} {A : Mat F m p}
  {t : TreeData} {G : Locations m t.1 (count t+1)}
  {S : Selection m} {J K : Selection p} {w : Mem Bool} {a : Mem ℤ}
variable {M : ℕ} {f : Fin (count t+1) → ℕ} {key : Depot F}

def planAt (z : Job F) (M : ℕ) : Plan :=
  let p := planTo z.1 M
  let f := measure z M
  (p.1,p.2.1,p.2.2.1,f,Forest.shift z.1.1.1 z.1.2.2.1 p.2.1 f)

def order (z : Job F) := planAt z (extent z)
def tree (z : Job F) := (order z).2.2.2.2
def prepare (z : Job F) := supplied z.1 z.2 (order z)
def send (z : Job F) := (tree z,release (prepare z) (extent z))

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
local notation "E" => readTree m (tree Z)

theorem motion :
    E = G.move D (G.width S (fun i => min (extent Z) (f i))) := by
  rw [← measured b v u h lim]
  exact b.motion _

theorem commitment :
    Instruction G A W D J S E ∧ Feasible A W E J S := by
  rw [motion b v u h lim]
  refine ⟨⟨f,lim,?_⟩,(lim.apply b.fits h (fun _ _ => min_le_right _ _)).2⟩
  obtain ⟨_,k,⟨y,z⟩,e⟩ := bounded b v u h lim
  rw [e]
  split
  next a =>
    rw [ite_eq_left a] at z
    congr 1
    funext i
    unfold Locations.width
    split
    next q => exact min_eq_right (z _ q)
    · rfl
  next a =>
    rw [ite_eq_right a] at z
    refine ⟨k,y,z,?_⟩
    congr 1
    funext i
    unfold Locations.width
    split
    next q => exact min_eq_left (z _ q)
    · rfl

theorem prepared :
    Ready A W J S (Ordinary.shift E (extent Z)) (prepare Z) := by
  apply u.adjust v
  intro i
  let d := extent Z
  let c := measure Z d
  let k := G.site i.val
  have q : c k.val ≤ d := by
    have s := congrFun (measured (M:=d) b v u h lim) k
    change measure Z d k.val ≤ d
    rw [s,Locations.width]
    split
    · exact min_le_left _ _
    · exact Nat.zero_le _
  have y : (order Z).2.1.2.1 i.val.val = k.val := (b.seat i.val).symm
  change (readTree m t).price i.val - (uplift m (order Z) i.val.val:ℤ) = _
  rw [show E = G.move D (fun j => c j.val) from b.motion _,uplift,tab_in _ _ i.val.isLt,y]
  change (readTree m t).price i.val - ((d-c k.val:ℕ):ℤ) =
    (readTree m t).price i.val + c k.val - d
  omega

end NR53.Branched
