import NR15.Root.HiRich
import NR15.Root.HiRoute

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

def fragment (x : Cabinet F) (i : Fin n) (t : ℕ) :=
  shaft (x.2 i.val) (x.1.1.1.1.2.1 i.val) t

def bottom (x : Cabinet F) (i : Fin n) :=
  label x i.val (depth x i.val)

structure Stems (x y : Cabinet F) (i : Fin n) (a b : ℕ) : Prop where
  sizes : depth x i.val + b = depth y i.val + a
  pos : a < depth x i.val
  stem : ∀ t < depth x i.val - a, fragment x i t = fragment y i t
  foot : bottom x i = bottom y i

theorem stems (c : Catalog n x f) (v : Catalog n y g)
    (z : Shadow n f g s) (m : i ∈ P k) (p : Deep n f s k)
    (d : Coupled n f g k l) (e : above f i U k = a) (u : above g i V l = b)
    (y₀ : bottom x i = bottom y i) : Stems x y i a b := by
  subst a b
  have b₀ := (up m d.left).trans (c.height _)
  have b₁ := (up (d.mem.mp m) d.right).trans (v.height _)
  have z₁ := d.count i m
  refine ⟨by omega,c.bound d.left m,?_,y₀⟩
  intro t r₀
  obtain ⟨k',g₀,h₀,z₀⟩ := selected (i:=i) (f:=f) (a:=t) (t:=k+1) (by
    rw [succ m];omega)
  have h : Deep n f s k' := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ g₀) with s|rfl
    · exact down z.old p m s h₀
    exact p
  obtain ⟨l',p₀⟩ := z.saved _ h
  have n₁ := p₀.mem.mp h₀
  have r := p₀.data i h₀
  rw [c.value p₀.left h₀,v.value p₀.right n₁,← p₀.count i h₀,z₀] at r
  exact r

namespace Stems
variable (v : Stems x y i a b)
include v

theorem next : b < depth y i.val := by have := v.sizes; have := v.pos;omega

theorem address (s : t ≤ depth x i.val - a) :
    label x i.val (depth x i.val-t) = label y i.val (depth y i.val-t) := by
  cases t with
  | zero => exact v.foot
  | succ t =>
    have e := v.sizes
    have g : depth x i.val - a = depth y i.val - b := by omega
    have f₀ : t+1+(depth x i.val-(t+1)) = depth x i.val := by omega
    have f₁ : t+1+(depth y i.val-(t+1)) = depth y i.val := by omega
    rw [← shaft_label (i:=i) f₀,← shaft_label (i:=i) f₁]
    exact congrArg Prod.fst (v.stem _ s)

theorem head (s : t < depth x i.val - a) :
    ((x.2 i.val).2.2 t).2.1 = ((y.2 i.val).2.2 t).2.1 := by
  have q := v.address s.le
  have p := v.sizes
  rw [Level.label,Level.label,ite_eq_right (show depth x i.val-t ≠ 0 by omega),
    ite_eq_right (show depth y i.val-t ≠ 0 by omega),Nat.sub_sub_self (by omega : t ≤ depth x i.val),
    Nat.sub_sub_self (by omega : t ≤ depth y i.val)] at q
  exact q

theorem clone : Twig.Clone (past x a i) (past y b i) := by
  have p := v.sizes
  constructor
  · rw [Level.past_depth,Level.past_depth];omega
  · intro t h
    rw [Level.past_depth] at h
    rw [Level.past_data,Level.past_data]
    exact v.head h
  intro t h
  rw [Level.past_depth] at h
  rw [Level.past_data,Level.past_data]
  exact congrArg (fun u => u.2.2) (v.stem _ h)

theorem child : label x i.val (a+1) = label y i.val (b+1) := by
  rw [← Level.next_label,← Level.next_label]
  apply v.clone.pin
  rw [Level.past_depth];exact Nat.sub_pos_of_lt v.pos

theorem scalar : Slice.scalar x a i.val = Slice.scalar y b i.val := by
  rw [Slice.scalar,Slice.scalar,Slice.pileAt,Slice.pileAt,Pile.slice_agrees,Pile.slice_agrees]
  apply v.clone.coeff
  rw [Level.past_depth];exact Nat.sub_pos_of_lt v.pos

end Stems
end Logbook
end NR15.Root.High
