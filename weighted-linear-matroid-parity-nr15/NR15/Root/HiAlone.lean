import NR15.Root.HiDeep
import NR15.Cedar.Unique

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

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {u v : Slip F (Fin n)} {xs ys zs : List (Slip F (Fin n))}

def Thick (n : ℕ) (f : Replace.Packet F) :=
  ∀ k < f.1, ¬ Tiny (Old.area n f k)

structure Alone (n : ℕ) (f : Replace.Packet F) (k : ℕ) : Prop where
  thick : ¬ Tiny (Old.area n f k)
  solo : ∀ l < f.1, l ≤ k + 1 → Old.area n f l = Old.area n f k →
    (f.2.1.2 l).1 = (f.2.1.2 k).1 → l = k

theorem Coupled.pin (r₀ : Coupled n f g k l) (e : i ∈ P k) :
    (f.2.1.2 k).1 = (g.2.1.2 l).1 :=
  congrArg (fun u : Entry F => u.1) (r₀.data i e)

theorem Deep.pred (p : Deep n f (d+1) k) : Deep n f d k :=
  ⟨p.1,fun i m => Nat.lt_of_succ_lt (p.2 i m)⟩

namespace Shadow
variable (h : Shadow n f g d)
include h

theorem next (p : Deep n f (d+1) k) (c : Coupled n f g k l)
    (z : i ∈ Q l) (w : i ∈ Q (l+1)) :
    ∃ a, Pair n f g d a (l+1) := by
  have m := c.mem.mpr z
  have h₁ := p.2 i m
  have h₂ := up m c.left
  have h₃ : count g i (l+1) = count f i k + 1 := by rw [succ z,c.count i m]
  obtain ⟨a,r,e,y⟩ := selected (show count g i (l+1) < count f i U by omega)
  have u₀ : Deep n f d a := by
    apply deeper h.old p m _ r e (by omega)
    exact (earlier m e).mp (by omega)
  obtain ⟨t,v⟩ := h.saved a u₀
  have q := unique (v.mem.mp e) w ((v.count i e).symm.trans y)
  exact ⟨a,u₀,q ▸ v⟩

theorem near (p : Deep n f (d+1) k) (c : Coupled n f g k l)
    (z : i ∈ Q l) (e : b ≤ l+1) (m : i ∈ Q b) :
    ∃ a, Pair n f g d a b := by
  rcases lt_trichotomy b l with y|rfl|y
  · exact h.lower ⟨k,p.pred,c⟩ y z m
  · exact ⟨k,p.pred,c⟩
  rw [Nat.le_antisymm e y]
  exact h.next p c z (by rwa [← Nat.le_antisymm e y])

theorem alone (t : Thick n f) (w : Distinct n f) (u₀ : l ∈ Used n f g (d+1)) :
    Alone n g l := by
  obtain ⟨k,p,c⟩ := u₀
  obtain ⟨i,m,_⟩ := h.old.named k p.1
  refine ⟨c.area ▸ t k p.1,?_⟩
  intro b _ e a₀ b₀
  obtain ⟨a,r₀,y⟩ := h.near p c (c.mem.mp m) e (a₀.symm ▸ c.mem.mp m)
  have eq : P a = P k := y.area.trans (a₀.trans c.area.symm)
  have q := w a r₀.1 k p.1 eq ((y.pin (eq.symm ▸ m)).trans (b₀.trans (c.pin m).symm))
  exact h.single ⟨r₀,y⟩ (q.symm ▸ (show Pair n f g d k l from ⟨p.pred,c⟩))

theorem below (z : l ∈ Used n f g (d+1)) (m : i ∈ Q l) (r : b ≤ l)
    (p : i ∈ Q b) : b ∈ Used n f g (d+1) := by
  rcases r.eq_or_lt with rfl|g₀
  · exact z
  obtain ⟨k,u₀,c⟩ := z
  obtain ⟨a,r₀,_,y⟩ := h.braid.other (show Pair n f g d k l from ⟨u₀.pred,c⟩) _ m _ g₀ p
  exact ⟨a,down h.old u₀ (c.mem.mpr m) r₀ (y.mem.mpr p),y⟩

end Shadow
end Logbook
end NR15.Root.High
