import NR15.Wade.Complete

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tangent

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge NR53.Wedge.Spin.Crop
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar NR15.Crag
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)
variable {F : Type} [Field F] [DecidableEq F] {n m a b k l t : ℕ}
  {e : Fin m ↪ Fin n} {i j z : Fin m}
  {p p' q q' : Pile F} {x y : Cabinet F} {r : Fin n → Fin n} {s : Fin m → Fin m}
  {A N : Matrix (Fin n) (Fin n) F} {B : Matrix (Fin m) (Fin m) F}
  {D : Plate F n} {E : Plate F m} {L G : Set (Fin m)}

  {h : Fin n → Pile F} {h' : Fin m → Pile F} {f g : Replace.Packet F}
open NR15.Wade
local notation "P" => Old.area n f
local notation "Q" => Old.area m g
variable {f' : Replace.Packet F} {c : Fin m → ℕ} {o : ℕ}

structure Rooted (e : Fin m ↪ Fin n) (x y : Cabinet F) (i : Fin m) (a b : ℕ) : Prop where
  len : depth x (e i).val - a = depth y i.val - b
  stem : ∀ t < depth y i.val - b,
    Spans e (Logbook.fragment x (e i) t).1 (Logbook.fragment y i t).1 ∧
      (Logbook.fragment x (e i) t).2 = (Logbook.fragment y i t).2
  foot : Spans e (bottom x (e i)) (bottom y i)

namespace Rooted
variable (v : Rooted e x y i a b)
include v

theorem head (r : t < depth y i.val - b) :
    Spans e ((x.2 (e i).val).2.2 t).2.1 ((y.2 i.val).2.2 t).2.1 := by
  have x₀ : t < depth x (e i).val := by have := v.len;omega
  cases t with
  | zero =>
    have d := v.foot
    rw [bottom,bottom,Level.label,Level.label,ite_eq_right x₀.ne',ite_eq_right
      (show depth y i.val ≠ 0 by omega),Nat.sub_self,Nat.sub_self] at d
    exact d
  | succ t =>
    have d := (v.stem t (by omega)).1
    have d₀ : t+1 < (x.2 (e i).val).2.1 := x₀
    have d₁ : t+1 < (y.2 i.val).2.1 := show t+1 < depth y i.val by omega
    simp only [Logbook.fragment,shaft,ite_eq_right d₀.ne,ite_eq_right d₁.ne] at d
    exact d

theorem link : Bridge e (past x a (e i)) (past y b i) := by
  refine ⟨by rw [Level.past_depth,Level.past_depth,v.len],?_,?_⟩
  · intro t m
    rw [Level.past_depth] at m
    rw [Level.past_data,Level.past_data]
    exact v.head m
  intro t m
  rw [Level.past_depth] at m
  rw [Level.past_data,Level.past_data]
  exact congrArg Prod.snd (v.stem _ m).2

theorem ground (m : t < depth y i.val - b) (g : TrueDepth (x.2 (e i).val))
    (q : TrueDepth (y.2 i.val)) :
    ((x.2 (e i).val).2.2 t).1 = ((y.2 i.val).2.2 t).1 := by
  have := v.len
  have d : t < (x.2 (e i).val).2.1 := show t < depth x (e i).val by omega
  have d₁ : t < (y.2 i.val).2.1 := show t < depth y i.val by omega
  cases t with
  | zero => rw [(g.below 0 d).mpr rfl,(q.below 0 d₁).mpr rfl]
  | succ t =>
    have p := congrArg Prod.fst (v.stem t (by omega)).2
    simp only [Logbook.fragment,shaft,ite_eq_right d.ne,ite_eq_right d₁.ne] at p
    exact p

theorem buried_eq (g : TrueDepth (x.2 (e i).val)) (q : TrueDepth (y.2 i.val)) :
    buried (e i) (past x a (e i)) = buried i (past y b i) := by
  rw [buried,buried,Level.past_depth,Level.past_depth,v.len]
  apply sum_congr rfl
  intro t h
  have u := v.head (mem_range.mp h)
  rw [Level.past_data,Level.past_data,v.ground (mem_range.mp h) g q]
  unfold adjust
  exact if_congr (by rw [eq_comm,u.fixed (i:=i),eq_comm]) rfl rfl

end Rooted

end NR15.Tangent
