import FastLDMI.TS2.Launch.Base

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Launch

open Recursive Activation Gauge Current
variable {m : ℕ} {K : Type} [Field K]
    {L M R : Matrix (Space m) (Space m) K} {B G Q : PairTable m K}
    {S : Chart (Nodes m) (Fin m) K} {α g : Labels m → K} {d : Axis (Space m)}
    {x y z : Store (Space m) K} {l u : ℤ}

def reset (q : Space m → ℤ) (l : ℤ) := fun i => if mate i = i then l else q i

def fresh (x : Store (Space m) K) (l : ℤ) (r : Space m → K) :=
  expose x (reset x.q l) (cut x.B + Gauge.spoke (main m) r)

def first (S : Chart (Nodes m) (Fin m) K) (α : Labels m → K) :=
  Gauge.admit (quiet S) (main m) (source α)

theorem no_fixed (α : Labels m → K) (i : Space m) (e : mate i = i) : source α i = 0 := by
  rcases i with i|i|i
  · rfl
  · cases e
  · cases e

theorem before (a : Alt S.mat) (α : Labels m → K) :
    Packet (quiet S) (side m) (main m) (source α) :=
  ⟨cut_alt a,rfl,rfl,(distinct _).symm,fun j => if_pos (e:=S.mat (main m) j) (Or.inl (b:=mate j = j) (show mate (main m) = main m from rfl)),no_fixed α⟩

theorem packet (a : Alt S.mat) (α g : Labels m → K) :
    Packet (first S α) (main m) (side m) (source g) := by
  refine ⟨(before a α).checked,rfl,rfl,distinct _,?_,no_fixed g⟩
  intro i
  change (cut S.mat - Gauge.spoke (main m) (source α)) (side m) i = 0
  have e : cut S.mat (side m) i = 0 := if_pos (e:=S.mat (side m) i) (Or.inl (b:=mate i = i) (show mate (side m) = side m from rfl))
  rw [sub_apply,e]
  by_cases h : i = main m
  · subst i
    rw [atTail _ _ _ (no_fixed α _ rfl),no_fixed α _ (show mate (side m) = side m from rfl)]
    simp
  rw [apart _ (distinct _).symm h,sub_zero]

theorem fresh_ok (f : Arbor.Forest (plant S) All x L) (a : Alt S.mat)
    (w : Activation.norm x.q ≤ l) (α : Labels m → K) :
    Arbor.Forest (first S α) All (fresh x l (pull L (source α))) L := by
  have e := erased f a w
  have k : prices (clean (plant S) x.q l) (main m) (-l) = reset x.q l := by
    funext i
    by_cases h : i = main m
    · subst i
      rw [prices,if_pos rfl,neg_neg]
      exact (if_pos (show mate (main m) = main m from rfl)).symm
    exact if_neg h
  have v := (before a α).ready e (l:=-l) (fun i _ => low w (plant S) i)
  change Arbor.Forest _ _
    (expose x (prices (clean (plant S) x.q l) (main m) (-l))
      (cut x.B + Gauge.spoke (main m) (pull L (source α)))) _ at v
  rw [k] at v
  exact v

end Launch

end
end FastLDMI.TS2
