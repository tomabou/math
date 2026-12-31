import Rank2.UniformForest.InteriorSeats
import Rank2.UniformForest.ControlCap

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue Ports Forest.Visit.Demand
open scoped Classical

variable {l : Layout Y} {o : Report Y}

structure Lists (l : Layout Y) (o : Report Y) where
  first : (starts Y o.exterior).Row
  second : (outside l o.exterior).Row
  third : (selected l o.interior).Row

namespace Lists

@[macro_inline] def create (l : Layout Y) (o : Report Y) : Run (Lists l o) :=
  let a := (starts Y o.exterior).row
  let b := (outside l o.exterior).row
  let c := (selected l o.interior).row
  ⟨⟨a.val,b.val,c.val⟩,a.work+b.work+c.work+32,max a.peak (max b.peak c.peak)⟩

abbrev fee (m : ℕ) := Catalog.charge m*3+32

theorem paid (l : Layout Y) (o : Report Y) :
    (create l o).work ≤ fee m ∧ (create l o).peak = 0 := by
  have ha := (starts Y o.exterior).built
  have hb := (outside l o.exterior).built
  have hc := (selected l o.interior).built
  refine ⟨?_,Nat.eq_zero_of_le_zero (max_le ha.peak (max_le hb.peak hc.peak))⟩
  have h := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add ha.work hb.work) hc.work) 32
  exact h.trans (by unfold fee;omega)

@[macro_inline] def leaves (u : Lists l o) := u.first.road.size+u.second.road.size+u.third.road.size

theorem counted (u : Lists l o) :
    (CapList.flagged (flag o.view)).card = u.leaves := by
  have hs {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) :
      (∑ i : I, if i ∈ s then 1 else 0) = s.card := by
    rw [← Finset.sum_filter]
    simp
  have hx (r : Visit Y) :
      (CapList.flagged (flag r)).card =
        r.first.starts.card+r.first.outside.card+r.reply.chosen.card := by
    rw [CapList.flagged,Finset.card_filter]
    simp only [Port,Fintype.sum_sum_type,flag,decide_eq_true_eq,hs,Nat.add_assoc]
  rw [hx,leaves,u.first.size,u.second.size,u.third.size]
  exact congrArg₂ Nat.add (congrArg₂ Nat.add
    (Fintype.card_coe o.view.first.starts).symm
    (Fintype.card_coe o.view.first.outside).symm)
    (Fintype.card_coe o.view.reply.chosen).symm

@[macro_inline] def accept (single : Bool) (d : ℕ) (u : Lists l o) :=
  decide ((if single then 1 else (d+7)/8) ≤ u.leaves)

theorem result (h : K → ℕ) (x : A K) (u : Lists l o) (single : Bool) (d : ℕ) :
    Neutral h (check o.view single d) x (accept single d u) := by
  let k := needed single d
  have h₀ : Returns h (CapList.scan (flag o.view) Finset.univ.toList k) x
      (CapList.picked (flag o.view) k,decide (k ≤ (Finset.univ.toList.filter (flag o.view)).length)) x := by
    unfold CapList.scan Flow.keep
    exact Returns.after (x:=(x,k)) ⟨rfl,rfl⟩ (Returns.walk h x (flag o.view) _ k)
  rw [← CapList.flagged_size,u.counted] at h₀
  unfold check CapList.run
  refine Neutral.bind (Neutral.bind h₀ (Neutral.label _ _ _)) ?_
  exact Neutral.label ..

@[macro_inline] def checkRun (l : Layout Y) (o : Report Y) (A : Wire) (c : ℕ)
    (single : Bool) (d : ℕ) :
    Marks (check (A:=A) o.view single d) (accept (l:=l) (o:=o) single d)
      c (fee m+16) where
  run _ _ := create l o
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨w,hw⟩ := result h x (create l o).val single d
    have hs := paid l o
    refine ⟨w,?_,?_⟩
    · rwa [hs.2]
    have := rate_large (N+w)
    exact (hs.1.trans (by omega : fee m ≤ c*w+(fee m+16))).trans (Nat.le_mul_of_pos_right _ (by omega))
  same _ _ _ := ⟨rfl,rfl⟩

end Lists
end Rank2.UniformForest.Interior
