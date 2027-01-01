import FastLDMI.Basin.Price

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Basin
open Arms Polar Gale Coast Arms.TJ Shoal
open Dag TF Loom
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q m : V → V} {B : Matrix V V K} {s t u H δ : Finset V}
    {f g x y : V → K} {A Y : Site V K} {P : List (Site V K)}
    {p : V} {l r : List V} {k n a j c : ℕ} {d : Axis V}
    {N : List (Block V K)} {o : Many.Extended.Reply V K}
    {F : TF.Book V K n} {j₀ : Fin n → V}
    {M L R : List (TF.Band (Fin a) V K)} {X : TF.Band (Fin a) V K}
    {v : Fin a → V → K} {u₀ : Fin a → Finset V}
    {C : Board (Fin a) K} {T : List (Fin a × Fin a)}
    {i i' : Fin a}

variable [DecidableEq K]

variable {w : Fit h q B A p H δ m l r k c N t o F j₀ v u₀ M}

variable {ρ : Seat a → K} {ξ : Stop V n → K}

variable {Q : V → ℤ} {e : Stop V n}


namespace Fit
include w

theorem fixed (u : Colors B univ Q) (x : Mono A.zone Q A.normal) :
    Uniform A.zone Q (place p v) (close a B A (flat N) p) :=
  palette u x (w.pure u) w.main _ w.contact

theorem extra (u : Colors B univ Q) (x : Mono A.zone Q A.normal) (y : Stop.ok l e) :
    Uniform A.zone Q (Function.update (place p v) (gap a) (Stop.col F e))
      (Wave.put (close a B A (flat N) p) (gap a) (cols a B A (flat N) F e)) := by
  refine palette u x ?_ ?_ (index a A.pivot (flat N)) ?_
  · intro i
    by_cases h : i = gap a
    · subst i;rw [Function.update_self];exact w.entry u y
    rw [Function.update_of_ne h];exact w.pure u i
  · intro i
    by_cases h : i = gap a
    · subst i;simp only [Wave.put,Function.update_self,cols,tip]
    simpa only [Wave.put,Function.update_of_ne h] using w.main i
  intro i j r
  by_cases h : i = gap a
  · subst i
    simp only [Wave.put,Function.update_self,cols] at r ⊢
    exact tip_entry j r
  simp only [Wave.put,Function.update_of_ne h] at r ⊢
  exact w.contact i j r

end Fit


end
end FastLDMI.Basin
