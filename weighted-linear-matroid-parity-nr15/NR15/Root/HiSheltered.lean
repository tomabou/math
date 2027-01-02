import NR15.Root.HiLocate
import NR15.Root.HiShelter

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

structure Coupled (n : ℕ) (f g : Replace.Packet F) (k l : ℕ) : Prop where
  left : k < f.1
  right : l < g.1
  area : Old.area n f k = Old.area n g l
  count : ∀ i ∈ Old.area n f k, count f i k = count g i l
  data : ∀ i ∈ Old.area n f k, item f k i.val = item g l i.val

structure Sheltered (n : ℕ) (f g : Replace.Packet F) (m : ℕ) : Prop where
  old : Marked n f f.1
  new : Marked n g g.1
  cap : ∀ i : Fin n, count f i f.1 ≤ count g i g.1 + m ∧ count g i g.1 ≤ count f i f.1 + m
  saved : ∀ k < f.1, ∀ i ∈ Old.area n f k, m < above f i f.1 k →
    ∃ l, Coupled n f g k l

variable (c : Catalog n x f) (v : Catalog n y g)
  (h : Level.Sound n x) (w : Level.Sound n y) (a₀ : Shelter.Across (deck n x) (deck n y) d)
include c v h w a₀

theorem coupled (b₀ : k < U) (m : i ∈ P k) (z : d < above f i U k) :
    ∃ l, Coupled n f g k l := by
  let t := above f i U k
  have s : d < t := z
  have u : t < Level.depth x i.val := c.bound b₀ m
  obtain ⟨t',e⟩ := Shelter.away a₀ s.le u
  have e₀ : Level.depth x i.val + t' = Level.depth y i.val + t := e
  have u' : t' < Level.depth y i.val := by omega
  obtain ⟨l,b₁,m',z'⟩ := v.row i u'
  obtain ⟨p,q,j⟩ := a₀.saved i t t' s.le u e
  have b : P k = Q l := by
    rw [c.area h b₀ m,v.area w b₁ m',z'];exact congrArg Prod.snd p
  have y₀ (j₀ : Fin n) (o : j₀ ∈ P k) :
      count f j₀ k = count g j₀ l ∧ item f k j₀.val = item g l j₀.val := by
    have o' : j₀ ∈ Q l := b ▸ o
    have l₀ : above f j₀ U k = t := rank c.marked b₀ o m
    have l₁ : above g j₀ V l = t' := (rank v.marked b₁ o' m').trans z'
    have y₁ : count f j₀ k + 1 + t = Level.depth x j₀.val := by
      rw [←l₀,up o b₀,c.height]
    have y₂ : count g j₀ l + 1 + t' = Level.depth y j₀.val := by
      rw [←l₁,up o' b₁,v.height]
    have e₁ : Level.depth x j₀.val + t' = Level.depth y j₀.val + t :=
      j j₀ (c.area h b₀ m ▸ o)
    have u₀ : t < Level.depth x j₀.val := by omega
    obtain ⟨p₀,q₀,_⟩ := a₀.saved j₀ t t' s.le u₀ e₁
    have e₂ : Level.depth x j₀.val + (t'-1) = Level.depth y j₀.val + (t-1) := by
      have ra : Level.depth x j₀.val ≤ Level.depth y j₀.val+d := a₀.down j₀
      omega
    have q₁ := (a₀.saved j₀ (t-1) (t'-1) (by omega)
      (show t-1 < Level.depth x j₀.val by omega) e₂).2.1
    refine ⟨by omega,Prod.ext ?_ ?_⟩
    · change (f.2.1.2 k).1 = (g.2.1.2 l).1
      rw [c.index h b₀ o,v.index w b₁ o',l₀,l₁]
      exact congrArg Fin.val (congrArg Prod.fst p₀)
    rw [c.data b₀ o,v.data b₁ o',l₀,l₁]
    refine Prod.ext ?_ (congrArg (fun a => a.2.2.1) q₀)
    have u₂ : 0 < t' := by
      have ra : Level.depth x j₀.val ≤ Level.depth y j₀.val+d := a₀.down j₀
      omega
    change duration _ t = duration _ t'
    rw [← Nat.sub_add_cancel (show 1 ≤ t by omega),← Nat.sub_add_cancel u₂,duration,duration]
    exact congrArg Prod.fst q₁
  exact ⟨l,b₀,b₁,b,fun i u => (y₀ i u).1,fun i u => (y₀ i u).2⟩

theorem shelter : Sheltered n f g d := by
  refine ⟨c.marked,v.marked,fun i => ?_,fun _ z _ m y => coupled c v h w a₀ z m y⟩
  rw [c.height,v.height]
  exact ⟨a₀.down i,a₀.upto i⟩

end Logbook
end NR15.Root.High
