import NR15.Flag.Tagged

/-! FV1 and its evaluations on the actual legal input associated with
a choice, as opposed to a possibly cancelling homogeneous sum. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Pf.Tag
open Polynomial Finset
variable {I F : Type*} [CommRing F] {A : I → I → F} {l t : List I}
  {ss : List (Raw I)} {m : ℕ} {e : Powers I}

def lift (A : I → I → F) := fun i j => const I (A i j)

theorem c_const (u : I → F) (f : Form I F) (t : List I) :
    c (fun i => const I (u i)) (fun l => const I (f l)) t = const I (c u f t) := by
  induction t generalizing f with
  | nil => simp [const,c]
  | cons i t ih =>
    erw [c,c,ih (front i f)]
    simp only [const,map_sub,map_mul]

theorem pf_lift (A : I → I → F) : pf (lift A) = fun l => const I (pf A l) := by
  symm
  apply Represents.unique
  refine ⟨by simp [const,(pf_ok A).unit],?_⟩
  intro i
  funext l
  unfold lift
  rw [c_const]
  exact congrArg (const I) (congrFun ((pf_ok A).laplace i) l)

theorem Skew.lifted (h : Pf.Skew A) : Pf.Skew (lift A) :=
  fun i j => by simp only [lift,const,h i j,map_neg]

/-- Realization of the full Pfaffian of a *particular* side choice. -/
theorem Pick.response (u : Pick ss l m e) (A : I → I → F) (t : List I) :
    read (bracket (lift A) (stars F ss) t) m e = pf A (l++t) := by
  unfold bracket
  rw [pf_lift]
  exact recover u _ _

theorem process_base (f : Form I (Series I F)) (ss : List (Raw I)) (t : List I) :
    (process f (stars F ss) t).coeff 0 = (f t).coeff 0 := by
  induction ss generalizing f with
  | nil => rfl
  | cons s ss ih =>
    rw [stars,process,ih]
    simp [Star.add,mark,weight,finsetSum_coeff,mul_assoc]

theorem base (A : I → I → F) (ss : List (Raw I)) (x y : I) :
    (bracket (lift A) (stars F ss) [x,y]).coeff 0 = MvPolynomial.C (A x y) := by
  unfold bracket
  rw [process_base,(pf_ok _).pair]
  simp [lift,const]

theorem dead (a : ∀ l, Choices (stars F ss) l → l ++ t ≠ [] → pf A (l++t) = 0) :
    Dead (pf (lift A)) (stars F ss) t := by
  intro l u n
  simp only [pf_lift,a _ u n]
  simp [const]

variable {E J : Type*}

/-- The tests and arms can have different index types. -/
structure Family (A : I → I → F) (ss : List (Raw I)) (E J : Type*) where
  x : I
  y : I
  test : E → I
  arm : J → I
  skew : Pf.Skew A
  quiet : ∀ l, Choices (stars F ss) l → l ≠ [] → pf A l = 0
  noPair : ∀ j l, Choices (stars F ss) l → pf A (l++[y,arm j]) = 0
  hit : ∃ l m e, Pick ss l m e ∧ pf A (l++[x,y]) ≠ 0

namespace Family
variable (w : Family A ss E J)

def circuit : Circuit (Base I F) E J where
  F := bracket (lift A) (stars F ss) [w.x,w.y]
  P i := bracket (lift A) (stars F ss) [w.x,w.arm i]
  G e := bracket (lift A) (stars F ss) [w.test e,w.y]
  Q e i := bracket (lift A) (stars F ss) [w.test e,w.arm i]
  nonzero := by
    obtain ⟨l,m,k,p,h⟩ := w.hit
    intro z
    apply h
    rw [← p.response A [w.x,w.y],z,read,coeff_zero]
    rfl

theorem result (v : E) (j : J) :
    w.circuit.result v j =
      bracket (lift A) (stars F ss) [w.x,w.y,w.test v,w.arm j] := by
  symm
  apply four (Skew.lifted w.skew)
  · apply dead
    simpa using w.quiet
  · exact dead (fun l h _ => w.noPair _ _ h)

theorem value (v : E) (j : J) :
    w.circuit.value v j = MvPolynomial.C (A (w.test v) (w.arm j)) :=
  base A ss _ _

theorem recover_result (v : E) (j : J) (u : Pick ss l m e) :
    read (w.circuit.result v j) m e = pf A (l ++ [w.x,w.y,w.test v,w.arm j]) := by
  rw [w.result]
  exact u.response _ _

theorem low (v : E) (j : J) (u : Pick ss l m e) {n : ℕ}
    (b : Order.Low (w.circuit.result v j) n) (a : m < n) :
    pf A (l ++ [w.x,w.y,w.test v,w.arm j]) = 0 := by
  rw [← w.recover_result v j u,read,b m a]
  rfl

end Family
end NR15.Flag.Pf.Tag
