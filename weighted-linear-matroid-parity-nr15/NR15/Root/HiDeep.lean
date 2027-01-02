import NR15.Root.HiSheltered
import NR15.Tier.WwPair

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

def Deep (n : ℕ) (f : Replace.Packet F) (d k : ℕ) :=
  k < f.1 ∧ ∀ i ∈ Old.area n f k, d < above f i f.1 k

def Pair (n : ℕ) (f g : Replace.Packet F) (d k l : ℕ) :=
  Deep n f d k ∧ Coupled n f g k l

def Used (n : ℕ) (f g : Replace.Packet F) (d : ℕ) :=
  {l | ∃ k, Pair n f g d k l}

structure Shadow (n : ℕ) (f g : Replace.Packet F) (d : ℕ) : Prop where
  old : Marked n f f.1
  new : Marked n g g.1
  saved : ∀ k, Deep n f d k → ∃ l, Coupled n f g k l

theorem Sheltered.shadow (a₀ : Sheltered n f g d) : Shadow n f g d := by
  refine ⟨a₀.old,a₀.new,?_⟩
  intro k h
  obtain ⟨i,m,_⟩ := a₀.old.named k h.1
  exact a₀.saved k h.1 i m (h.2 i m)

theorem deepen (u : Marked n f U) (e : k < U) (q : i ∈ P k)
    (g₁ : d < above f i U k) : Deep n f d k :=
  ⟨e,fun _ m => g₁.trans_eq (rank u e q m)⟩

theorem down (u : Marked n f U) (h : Deep n f d k) (q : i ∈ P k) (b : a < k)
    (m : i ∈ P a) : Deep n f d a :=
  deepen u (b.trans h.1) m ((h.2 _ q).trans ((before m q (b.trans h.1) h.1).mpr b))

theorem deeper (u : Marked n f U) (h : Deep n f (d+1) k) (q : i ∈ P k)
    (b : k < a) (e : a < U) (m : i ∈ P a) (c : count f i k + 1 = count f i a) :
    Deep n f d a := by
  apply deepen u e m
  have := h.2 _ q
  have := up q h.1
  have := up m e
  omega

theorem Coupled.mem (u : Coupled n f g k l) : i ∈ P k ↔ i ∈ Q l :=
  Set.ext_iff.mp u.area i

theorem parallel (m : Coupled n f g a b) (z : Coupled n f g k l)
    (p : i ∈ Q b) (q : i ∈ Q l) : a < k ↔ b < l := by
  have w := m.mem.mpr p
  have y := z.mem.mpr q
  rw [← earlier w y,m.count i w,z.count i y,earlier p q]

namespace Shadow
variable (u : Shadow n f g d)
include u

theorem single : Vote.Single (Pair n f g d) := by
  intro k a b p q
  obtain ⟨i,z,_⟩ := u.old.named k p.1.1
  exact unique (p.2.mem.mp z) (q.2.mem.mp z) ((p.2.count i z).symm.trans (q.2.count i z))

theorem braid :
    Vote.Braid P Q U V (Function.Embedding.refl (Fin n)) (Pair n f g d) := by
  refine ⟨u.old.sorted,u.new.sorted,fun _ _ q => ⟨q.2.left,q.2.right⟩,
    fun _ _ q => q.2.area.trans (Set.image_id _).symm,?_,?_,?_,
    fun _ _ _ _ _ _ _ w => w⟩
  · intro k l z i m a b e
    have n₁ := down u.old z.1 (z.2.mem.mpr m) b e
    obtain ⟨s,p⟩ := u.saved a n₁
    exact ⟨s,(parallel p z.2 (p.mem.mp e) m).mp b,n₁,p⟩
  · intro k l z i m b t e
    have g₁ := z.2.mem.mpr m
    have y : count g i b < count f i k := (inc e t).trans_eq (z.2.count i g₁).symm
    obtain ⟨a,w,v,h⟩ := selected y
    have p := down u.old z.1 g₁ w v
    obtain ⟨s,r⟩ := u.saved a p
    have l₀ := unique (r.mem.mp v) e ((r.count i v).symm.trans h)
    exact ⟨a,w,p,l₀ ▸ r⟩
  intro _ _ _ _ m z e i p q
  exact (parallel m.2 z.2 p q).mp e

theorem lower (z : l ∈ Used n f g d) (e : b < l) (m : i ∈ Q l)
    (q : i ∈ Q b) : b ∈ Used n f g d := by
  obtain ⟨_,w⟩ := z
  obtain ⟨k,_,t⟩ := u.braid.other w i m b e q
  exact ⟨k,t⟩

end Shadow
end Logbook
end NR15.Root.High
