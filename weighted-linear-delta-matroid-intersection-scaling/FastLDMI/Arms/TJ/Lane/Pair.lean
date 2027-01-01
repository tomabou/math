import FastLDMI.Arms.TJ.Lane.One

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Lane

variable {A I K : Type} [Fintype A] [LinearOrder A] [Fintype I] [LinearOrder I] [Field K]
    {a b : A} {i j k : I} {J : A → Board I K} {R : I → I → K}
    {ρ : I → K} {t w : Finset I}

variable {x y z : Idx A I} {S U : Finset (Idx A I)}
    {u : Col (Idx A I) K} {v : Col I K}

def lift (a : A) (v : Col I K) : Col (Idx A I) K :=
  ⟨0,v.e,split (fun b => if b = a then v.f else 0) v.r⟩

def compact (a : A) (u : Col (Idx A I) K) : Col I K :=
  ⟨u.r (src a),u.e,fun i => u.r (pos i)⟩

theorem lift_on (a : A) (h : v.on t) : (lift a v).on (bundle a t) := by
  intro x
  induction x using Lane.cases with
  | u b =>
    intro y
    exact if_neg (fun e => y (src_bundle.mpr e))
  | v i => exact fun y => h i (fun e => y (pos_bundle.mpr e))

theorem compact_on (h : u.on (bundle a t)) : (compact a u).on t :=
  fun i e => h _ (fun y => e (pos_bundle.mp y))

theorem lift_zero (h : lift a v = 0) : v = 0 := by
  have b : (lift a v).r (src a) = 0 := by rw [h];rfl
  refine Col.ext ?_ (congrArg (fun w : Col (Idx A I) K => w.e) h) (funext fun i => ?_)
  · simpa [lift] using b
  exact congrArg (fun w => Col.r w (pos i)) h

theorem compact_zero (h : u.on (bundle a t)) (e : u.f = 0)
    (p : compact a u = 0) : u = 0 := by
  refine Col.ext e (congrArg (fun w : Col I K => w.e) p) (funext ?_)
  intro x
  induction x using Lane.cases with
  | u b =>
    by_cases r : b = a
    · subst b; exact congrArg Col.f p
    exact h _ (fun q => r (src_bundle.mp q))
  | v i => exact congrArg (fun w => Col.r w i) p

theorem lift_eval (w : Fit J R) :
    (lift a v).eval (columns J R ρ (pos i)) =
      v.eval (view (symbols (J a)) ρ i) := by
  rw [Col.eval,pos_col,dot_split]
  simp only [lift,split_src,split_pos,zero_mul,zero_add]
  rw [sum_eq_single a (fun b _ n => by simp [n]) (by simp),if_pos rfl,← w a]
  rw [Col.eval]
  exact by simp only [view,Symbol.atRow,symbols,Term.val,dotProduct];ring

theorem compact_eval (w : Fit J R) (h : u.on (bundle a t)) :
    u.eval (columns J R ρ (pos i)) =
      (compact a u).eval (view (symbols (J a)) ρ i) := by
  rw [Col.eval,pos_col,dot_split]
  simp only [split_src,split_pos,mul_zero,zero_add]
  rw [sum_eq_single a (fun b _ n => by rw [h _ (fun y => n (src_bundle.mp y)),zero_mul])
    (by simp),← w a]
  simp only [Col.eval,compact,view,Symbol.atRow,symbols,Term.val,dotProduct]
  ring

end Lane

end
end FastLDMI.Arms.TJ
