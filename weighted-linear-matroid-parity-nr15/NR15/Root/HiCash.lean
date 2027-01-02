import NR15.Root.HiParallel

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

theorem source_rate (h : Pile.Sums i.val (x.2 i.val)) (m : Level.Own x n) :
    Slice.initial x i.val = leafPrice n x i := by
  have e : Level.label x i.val 0 = (currentPin n x i).val := m _
  rw [Slice.initial,e,h.cash_eq]
  rfl

theorem buried_cash (h : Pile.Sums i.val (x.2 i.val)) (m : a < depth x i.val) :
    Pile.cash (Slice.pileAt x (a+1) i.val) i.val (label x i.val (a+1)) 0 = buried i (past x a i) := by
  have j := h.slice (a+1)
  change Pile.Sums i.val (Slice.pileAt x (a+1) i.val) at j
  have b : 0 < (past x a i).2.1 := by rw [Level.past_depth];exact Nat.sub_pos_of_lt m
  simp only [Pile.cash,zero_add,j.buried]
  rw [Slice.pileAt,Pile.slice_agrees,buried_step i b]
  rw [← Level.next_label]
  change adjust _ _ (past x (a+1) i).1 + buried i (past x (a+1) i) = _
  rw [Level.past_lower,add_comm]
  rfl

namespace Stems
variable (v : Stems x y i a b)
include v

theorem ground (h : t < depth x i.val - a) (g : TrueDepth (x.2 i.val))
    (q : TrueDepth (y.2 i.val)) :
    ((x.2 i.val).2.2 t).1 = ((y.2 i.val).2.2 t).1 := by
  have m := v.sizes
  have d : t < (x.2 i.val).2.1 := show t < depth x i.val from by omega
  have d₁ : t < (y.2 i.val).2.1 := show t < depth y i.val from by omega
  cases t with
  | zero => rw [(g.below 0 d).mpr rfl,(q.below 0 d₁).mpr rfl]
  | succ t =>
    have p := congrArg (fun u => u.2.1) (v.stem t (by omega))
    simp only [fragment,shaft,ite_eq_right d.ne,ite_eq_right d₁.ne] at p
    exact p

theorem buried_eq (g : TrueDepth (x.2 i.val)) (q : TrueDepth (y.2 i.val)) :
    buried i (past x a i) = buried i (past y b i) := by
  rw [buried,buried,Level.past_depth,Level.past_depth,
    show depth y i.val - b = depth x i.val - a by have := v.sizes;omega]
  apply sum_congr rfl
  intro t h
  rw [Level.past_data,Level.past_data,v.ground (mem_range.mp h) g q,v.head (mem_range.mp h)]

theorem paid (h : Pile.Sums i.val (x.2 i.val)) (h' : Pile.Sums i.val (y.2 i.val))
    (c : TrueDepth (x.2 i.val)) (d : TrueDepth (y.2 i.val)) (m : Level.Own x n) (l : Level.Own y n)
    (r : leafPrice n x i = leafPrice n y i) :
    Slice.wage x (a+1) i.val = Slice.wage y (b+1) i.val := by
  rw [Slice.wage,Slice.wage,source_rate h m,source_rate h' l,r,
    buried_cash h v.pos,buried_cash h' v.next,v.buried_eq c d]

end Stems
end Logbook
end NR15.Root.High
