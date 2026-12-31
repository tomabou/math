import Rank2.Internal.PowerF

/-! Compile a polynomial over the integers into additions,
subtractions and products of already compiled quantities.
The construction is independent of the field and its characteristic. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Polys
open Internal

variable {A : Wire} {I K : Type} [Field K] [DecidableEq K]

def constant (A : Wire) (a : ℤ) : PowerF A :=
  match a with
  | .ofNat n => Nat.rec (motive := fun _ => PowerF A) (.fixed (.lit false))
      (fun _ q => PowerF.add q (.fixed (.lit true))) n
  | .negSucc n => Nat.rec (motive := fun _ => PowerF A) (.sub (.fixed (.lit false)) (.fixed (.lit true)))
      (fun _ q => PowerF.sub q (.fixed (.lit true))) n

theorem constant_ok (a : ℤ) (x : A K) (t : K) :
    (constant A a).atValue x t = (a : K) := by
  rcases a with n|n
  · induction n with
    | zero => simp [constant]
    | succ n ih =>
        change (PowerF.add (constant A (.ofNat n)) (.fixed (.lit true))).atValue x t = _
        rw [PowerF.at_add,ih]
        simp
  · induction n with
    | zero => simp [constant]
    | succ n ih =>
        change (PowerF.sub (constant A (.negSucc n)) (.fixed (.lit true))).atValue x t = _
        rw [PowerF.at_sub,ih]
        simp
        ring

def evaluation (x : A K) (t : K) (v : I → PowerF A) : MvPolynomial I ℤ →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) (fun i => (v i).atValue x t)

theorem express (v : I → PowerF A) (p : MvPolynomial I ℤ) :
    ∃ q : PowerF A, ∀ (K : Type) [Field K] [DecidableEq K] (x : A K) (t : K),
      q.atValue x t = evaluation x t v p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨constant _ a,?_⟩
    intro K _ _ x t
    rw [constant_ok,evaluation,MvPolynomial.eval₂Hom_C]
    rfl
  | add p q hp hq =>
    obtain ⟨p',hp⟩ := hp
    obtain ⟨q',hq⟩ := hq
    exact ⟨.add p' q',fun K _ _ x t => by rw [PowerF.at_add,hp,hq,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨p',hp⟩ := hp
    refine ⟨.mul p' (v i),?_⟩
    intro K _ _ x t
    rw [PowerF.at_mul,hp,map_mul,evaluation,MvPolynomial.eval₂Hom_X']

/-! Keep a finite integer expression for the chosen expansion. No
field operations outside the coefficient machine are permitted in
the leaves, which makes the fixed six-site family executable. -/
inductive Recipe (I : Type) where
  | int (a : ℤ)
  | add (p q : Recipe I)
  | times (p : Recipe I) (i : I)

def Recipe.build (v : I → PowerF A) : Recipe I → PowerF A
  | .int a => constant A a
  | .add p q => .add (p.build v) (q.build v)
  | .times p i => .mul (p.build v) (v i)

theorem recipe (p : MvPolynomial I ℤ) :
    ∃ q : Recipe I, ∀ (A : Wire) (v : I → PowerF A) (K : Type)
      [Field K] [DecidableEq K] (x : A K) (t : K),
      (q.build v).atValue x t = evaluation x t v p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨.int a,?_⟩
    intro A v K _ _ x t
    rw [Recipe.build,constant_ok,evaluation,MvPolynomial.eval₂Hom_C]
    rfl
  | add p q hp hq =>
    obtain ⟨p',hp⟩ := hp
    obtain ⟨q',hq⟩ := hq
    refine ⟨.add p' q',?_⟩
    intro A v K _ _ x t
    rw [Recipe.build,PowerF.at_add,hp,hq,map_add]
  | mul_X p i hp =>
    obtain ⟨p',hp⟩ := hp
    refine ⟨.times p' i,?_⟩
    intro A v K _ _ x t
    rw [Recipe.build,PowerF.at_mul,hp,map_mul,evaluation,MvPolynomial.eval₂Hom_X']

def expansion (p : MvPolynomial I ℤ) : Recipe I := Classical.choose (recipe p)

def compile (v : I → PowerF A) (p : MvPolynomial I ℤ) : PowerF A :=
  (expansion p).build v

theorem compiled (v : I → PowerF A) (p : MvPolynomial I ℤ) (x : A K) (t : K) :
    (compile v p).atValue x t = evaluation x t v p :=
  Classical.choose_spec (recipe p) A v K x t

end Rank2.Expose.Polys
