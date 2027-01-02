import NR15.Root.HiPassage
import NR53.UncutBasis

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

def tier (n : ℕ) [NeZero n] (f : Replace.Packet F) (k : ℕ) := above f (Old.pin n f k) f.1 k

theorem known (h : Marked n f U) (e : k < U) :
    H k ∈ P k ∧ (f.2.1.2 k).1 = (H k).val := by
  obtain ⟨i,m,p⟩ := h.named k e
  simp [Old.pin,p,i.isLt,m]

theorem tier_eq (h : Marked n f U) (e : k < U) (m : i ∈ P k) :
    tier n f k = above f i U k := rank h e (known h e).1 m

theorem tier_lt (h : Marked n f U) (e : k < U) (w : l < U) (m : i ∈ P k) (v : i ∈ P l) :
    tier n f l < tier n f k ↔ k < l := by
  rw [tier_eq h e m,tier_eq h w v]
  exact before m v e w

theorem tier_same (h : Marked n f U) (e : k < U) (w : l < U) (m : i ∈ P k) (v : i ∈ P l)
    (s₀ : tier n f l = tier n f k) : k = l :=
  le_antisymm (le_of_not_gt (mt (tier_lt h w e v m).mpr s₀.symm.not_lt)) (le_of_not_gt (mt (tier_lt h e w m v).mpr s₀.not_lt)
  )

theorem Passage.tier_eq (c : Passage n f g I) (h₀ : Marked n f U) (h : Marked n g V) (e : k < U) :
    tier n f k = tier n g k := by
  have u := c.len
  have v := e.trans_eq u
  have q : H k ∈ Q k := (c.group _ e) ▸ (known h₀ e).1
  rw [Logbook.tier_eq h v q]
  exact congrArg₂ Nat.sub (c.total _) (c.num _ e)

structure Proper (n : ℕ) [NeZero n] (f : Replace.Packet F) : Prop where
  marked : Marked n f f.1
  off : ∀ k < f.1, Old.delta n f k (Old.pin n f k) = 0
  active : ∀ k < f.1, ∀ i, Old.delta n f k i ≠ 0 → i ∈ Old.area n f k

theorem advance_axis (i : Fin n) (k : ℕ) :
    A k (axis F i) = axis F i + D k i • axis F (H k) := by
  rw [Old.advance,Old.delta,Old.shear_eq,rebase_axis]

theorem axes (h : ∀ i, M (axis F i) = N (axis F i)) : M = N := by
  apply (Pi.basisFun F (Fin n)).ext
  intro i
  rw [Pi.basisFun_apply]
  exact h i

variable {b₀ : F} {h : Proper n f}

def Trace (f : Replace.Packet F) (i : Fin n) (d k : ℕ) :=
  ∃ l < k, i ∈ Old.area n f l ∧ tier n f l = d

def chunk (n : ℕ) [NeZero n] (f : Replace.Packet F) (d k : ℕ) (b₀ : F) :=
  colsMap fun i : Fin n =>
    if p : Trace f i d k then
      axis F i + (b₀ * Old.delta n f p.choose i) • axis F (Old.pin n f p.choose)
    else axis F i

theorem skip (v : ¬ Trace f i d k) :
    chunk n f d k b₀ (axis F i) = axis F i := by
  rw [chunk,colsMap_axis,dite_eq_right v]

namespace Proper
variable (a₀ : Proper n f)
include a₀

theorem act (u : k ≤ U) (e : l < k) (m : i ∈ P l) (q : tier n f l = d) :
    chunk n f d k b₀ (axis F i) = axis F i + (b₀ * D l i) • axis F (H l) := by
  have v : Trace f i d k := ⟨l,e,m,q⟩
  have r := v.choose_spec
  have p := tier_same a₀.marked (r.1.trans_le u) (e.trans_le u) r.2.1 m (q.trans r.2.2.symm)
  rw [chunk,colsMap_axis,dite_eq_left v,p]

theorem cancel (u : k ≤ U) (d : ℕ) (b₀ : F) :
    (chunk n f d k (-b₀)).comp (chunk n f d k b₀) = LinearMap.id := by
  apply axes
  intro i
  rw [LinearMap.comp_apply,LinearMap.id_apply]
  by_cases m : Trace f i d k
  · obtain ⟨l,e,r,q⟩ := m
    have c := e.trans_le u
    rw [a₀.act u e r q,map_add,map_smul,a₀.act u e r q,
      a₀.act u e (known a₀.marked c).1 q,a₀.off l c,mul_zero,zero_smul,add_zero,
      neg_mul,neg_smul,add_assoc,neg_add_cancel,add_zero]
  rw [skip m,skip m]

theorem none (u : k < U) (w : tier n f k ≥ d) (m : i ∈ P k) :
    ¬ Trace f i d k := by
  rintro ⟨l,e,r,q⟩
  exact ((tier_lt a₀.marked (e.trans u) u r m).mpr e).not_ge (q.symm ▸ w)

theorem idle (u : k < U) (w : tier n f k ≥ d) (m : i ∈ P k) :
    chunk n f d k b₀ (axis F i) = axis F i := skip (a₀.none u w m)

theorem unchanged (u : k < U) (h : ¬(i ∈ P k ∧ tier n f k = d)) :
    chunk n f d (k+1) b₀ (axis F i) = chunk n f d k b₀ (axis F i) := by
  by_cases m : Trace f i d (k+1)
  · obtain ⟨l,e,r,q⟩ := m
    have p : l < k := (Nat.le_of_lt_succ e).lt_of_ne (by rintro rfl;exact h ⟨r,q⟩)
    rw [a₀.act u e r q,a₀.act u.le p r q]
  rw [skip m,skip (show ¬ Trace f i d k from by
    rintro ⟨_,e,r,q⟩;exact m ⟨_,Nat.lt_succ_of_lt e,r,q⟩)]

end Proper
end Logbook
end NR15.Root.High
