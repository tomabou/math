import FastLDMI.Falcon.Terms

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Falcon
open Global.Finder Arms Polar Reef Crag Ibis Egret
noncomputable section
open Pulse Crane
variable {U K : Type} [Fintype U] [DecidableEq U] [Field K] [DecidableEq K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {l : List U}
    {r : Fin l.length → U} {t : Crane.Plan S h l r}
    {M R : List (V l)} {c : Crown S h l M}
    {D : Axis (V l)} {w₀ : Axis U} {n : ℕ}
    {o : Roster S h l} {b : Fringe S h l R}


theorem capacity (n b s : ℕ) (h : 1 ≤ s) (e : b ≤ 903*s) :
    Dale.fee n*b+1 ≤ budget n*s ∧ Dale.fee n*(b+s) ≤ budget n*s := by
  have := Nat.mul_le_mul_left (Dale.fee n) e
  unfold budget
  ring_nf at this ⊢;omega

include w o

theorem fit_budget (w₀ : Axis U) (D : Axis (V l)) (b : Fringe S h l R) (n : ℕ) :
    Budget w₀.len D.len (Heavy.side S h) (budget n) (Dale.fee n) (D.len+1)
      (301*(R.length+1)) := by
  obtain ⟨u,v⟩ := bounds (w:=w) w₀
  have x := side_bound o b
  refine ⟨u,v,by unfold budget;omega,(capacity n _ _ u (by omega)).1,by omega,?_⟩
  have := dimension o D w₀
  omega

theorem extract (w₀ : Axis U) (e : Ink U (V l) K) :
    (Heron.extract w₀ S l e.pick).Ensures (· = Ibis.support S h l e)
      (100*w₀.len*Heavy.side S h) := by
  refine ⟨Heron.extract_val (w:=w) o w₀ e.pick, (Heron.extract_time ..).trans ?_⟩
  have u := Nat.mul_le_mul_left w₀.len (roster_bound o)
  have v := (time_bound (w:=w) w₀ 0).1
  ring_nf at u ⊢;omega

theorem run_size (n : ℕ) (lim : 3*(Fintype.card U+1) ≤ 2^n)
    (b : Fringe S h l R) : R.length ≤ 2^n := by
  have y := side_bound o b
  have u := Crane.total S h
  omega

theorem ready (w₀ : Axis U) (D : Axis (V l)) (b : Fringe S h l R) (n : ℕ)
    (r : Fin l.length → U) (M : List (V l)) (T : Folio U (V l) K) (L : Ledger U (V l) K) :
    Ready w₀ D (context S B q h k p l r M) T S h L (Heron.extract w₀ S l)
      (Ibis.support S h l) (budget n) (Dale.fee n) (D.len+1) (301*(R.length+1)) :=
  ⟨frame l,fit_budget (w:=w) (o:=o) _ _ b n,fun e _ => extract (w:=w) (o:=o) _ e⟩

end
end FastLDMI.Falcon
