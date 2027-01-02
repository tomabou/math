import NR15.Root.HiPanorama
import NR15.Root.HiCursor

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}


open NR53.Wedge NR53.Skew NR53.Wedge.Spin NR53.Phys.Reader NR53.Phys.Reader.Collect
variable [NeZero n] {I : Set ℕ} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
local notation "H" => Old.pin n f
local notation "D" => Old.delta n f
local notation "A" => Old.advance n f

variable {b₀ : F} {h : Proper n f}

variable {u : Mem ℕ} {p₀ : ℕ → ℕ} {y₀ : Replace.Packet F}

variable {h₀ : ℕ} {f' g' : Replace.Packet F} {z : Mem ℕ}
open Matrix NR53.Skew.Hubs
variable {C : Matrix (Fin n) (Fin n) F} {W : Grid F}

abbrev Coefs (F : Type) := Mem (ℕ × F)

def contact (f : Replace.Packet F) (i k : ℕ) (b : F) : ℕ × F :=
  let v := (item f k i).2.2
  if v = 0 then (i,0) else (named f k,b*v)

def look (x : Cabinet F) (f : Replace.Packet F) (z : Mem ℕ) (d : ℕ) (b : F) (i : ℕ) :=
  if d < Level.depth x i then
    contact f i (z (Level.label x i d) - 1) b
  else (i,0)

def slice (n : ℕ) (x : Cabinet F) (f : Replace.Packet F) (z : Mem ℕ) (d : ℕ) (b : F) :
    Coefs F := tab (0,0) n (look x f z d b)

def Represents (h : ℕ) (M : (Fin n → F) →ₗ[F] (Fin n → F)) (a : Coefs F) :=
  ∀ i : Fin n, ∃ j : Fin n, (a i.val).1 = j.val ∧ (i.val < h ↔ j.val < h) ∧
    M (axis F i) = axis F i + (a i.val).2 • axis F j

theorem contact_eq (p : Face n h₀ f) (v : Duplicate n f f') (a : k < U) (m : i ∈ P k)
    (b : F) :
    ∃ j : Fin n, (contact f' i.val k b).1 = j.val ∧ (i.val < h₀ ↔ j.val < h₀) ∧
      (b * D k i) • axis F (H k) = (contact f' i.val k b).2 • axis F j := by
  have x : (item f' k i.val).2.2 = D k i := by rw [← v.item k a i m,offset p.law.marked a i]
  simp only [contact,x]
  change ∃ j : Fin n, (if D k i = 0 then (i.val,0) else (named f' k,b * D k i)).1 = j.val ∧
    (i.val < h₀ ↔ j.val < h₀) ∧ (b * D k i) • axis F (H k) =
      (if D k i = 0 then (i.val,0) else (named f' k,b * D k i)).2 • axis F j
  by_cases z : D k i = 0
  · exact ⟨i,by simp [z]⟩
  rw [ite_eq_right z]
  exact ⟨H k,(v.name k a).symm.trans (known p.law.marked a).2,p.tone k a i z,rfl⟩

theorem points (v : Duplicate n g g') (c : Catalog n x g)
    (q : Passage n f g I) (p : Proper n f)
    (e : k < U) (a : tier n f k = d) (m : i ∈ P k) :
    d < Level.depth x i.val ∧
    pointer n x g' d (Level.label x i.val d) = k+1 := by
  have r := e.trans_eq q.len
  have y := (q.tier_eq p.marked c.marked e).symm.trans a
  rw [q.group k e] at m
  rw [← pointer_congr n x d v.len v.name]
  exact ⟨(hit c r y m).1,pointer_ok c r y m⟩

theorem miss (c : Catalog n x g) (q : Passage n f g I) (p : Proper n f)
    (m : ¬ Trace f i d U) : ¬d < Level.depth x i.val := by
  intro e
  obtain ⟨l,b,m',u⟩ := c.row i e
  have r := b.trans_eq q.len.symm
  apply m
  exact ⟨l,r,(q.group l r) ▸ m',(q.tier_eq p.marked c.marked r).trans
    ((tier_eq c.marked b m').trans u)⟩

theorem shown (p : Face n h₀ f) (v : Duplicate n f f') (w : Duplicate n g g')
    (c : Catalog n x g) (q : Passage n f g I) (d : ℕ) (b : F) :
    Represents h₀ (chunk n f d U b)
      (slice n x f' (pointer n x g' d) d b) := by
  intro i
  rw [slice,tab_in _ _ i.isLt,look]
  by_cases m : Trace f i d U
  · obtain ⟨k,e,r,a⟩ := m
    obtain ⟨h,t⟩ := points w c q p.law e a r
    rw [ite_eq_left h,t,Nat.succ_sub_one,p.law.act le_rfl e r a]
    obtain ⟨j,l,u,y⟩ := contact_eq p v e r b
    exact ⟨j,l,u,congrArg _ y⟩
  rw [ite_eq_right (miss c q p.law m),skip m]
  exact ⟨i,rfl,Iff.rfl,by simp⟩

end Logbook
end NR15.Root.High
