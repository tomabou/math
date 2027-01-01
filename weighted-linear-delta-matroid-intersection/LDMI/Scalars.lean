import LDMI.Words

/-! Field operations are separate from weight operations. In particular,
the program can only branch on field elements through a zero test.
Reciprocals are guarded, even on inputs outside the precondition. -/
namespace LDMI.Prog
variable {K W Γ : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b i j : ℕ}

section
variable {x y : Γ → K}
def zero (m : Scale K W) (Γ : Type) : Prog m 0 3 (fun _ : Γ => (0 : K)) := prim m .fzero
def one (m : Scale K W) (Γ : Type) : Prog m 0 3 (fun _ : Γ => (1 : K)) := prim m .fone
def add (p : Prog m a i x) (q : Prog m b j y) :
    Prog m (max a b) (i+j+7) (fun z => x z + y z) := (p.pair q).act .add
def sub (p : Prog m a i x) (q : Prog m b j y) :
    Prog m (max a b) (i+j+7) (fun z => x z - y z) := (p.pair q).act .sub
def mul (p : Prog m a i x) (q : Prog m b j y) :
    Prog m (max a b) (i+j+7) (fun z => x z * y z) := (p.pair q).act .mul
def isZero (p : Prog m a i x) :
    Test m a (i+5) (fun z => x z = 0) := fromDec (p.act .isZero)
def neg (p : Prog m a i x) : Prog m a (3+i+7) (fun z => -x z) :=
  (((zero m Γ).sub p).fit _ _ (by omega) le_rfl).congr fun _ => zero_sub _
def inverse (m : Scale K W) : Prog m 0 3 (fun x : K => x⁻¹) := by
  have c : Prog m 0 3 (fun x : K => if (arithmetic K W).isZero x then
      (arithmetic K W).zero else (arithmetic K W).inv x) :=
    ⟨.reciprocal,by simp [Code.bound,Scale.cap],by simp [Code.space,Scale.cap],by simp [Code.nodes],trivial,.reciprocal,rfl⟩
  exact c.congr fun x => by
    simp only [arithmetic,decide_eq_true_eq]
    split
    next hx => rw [hx,inv_zero]
    rfl
def inv (p : Prog m a i x) : Prog m a (i+5) (fun z => (x z)⁻¹) :=
  (p.seq (inverse m)).fit _ _ (by omega) le_rfl
def div (p : Prog m a i x) (q : Prog m b j y) :
    Prog m (max a b) (i+(j+5)+7) (fun z => x z / y z) :=
  (p.mul q.inv).congr fun _ => (div_eq_mul_inv _ _).symm
end

section
variable {x y : Γ → W}
def nil (m : Scale K W) (Γ : Type) : Prog m 0 3 (fun _ : Γ => (0 : W)) := prim m .wzero
def plus (p : Prog m a i x) (q : Prog m b j y) :
    Prog m (max a b) (i+j+7) (fun z => x z + y z) := (p.pair q).act .plus
def minus (p : Prog m a i x) (q : Prog m b j y) :
    Prog m (max a b) (i+j+7) (fun z => x z - y z) := (p.pair q).act .minus
def half (p : Prog m a i x) : Prog m a (i+5) (fun z => x z / 2) := p.act .half
def opp (p : Prog m a i x) : Prog m a (3+i+7) (fun z => -x z) :=
  (((nil m Γ).minus p).fit _ _ (by omega) le_rfl).congr fun _ => zero_sub _
def leW (p : Prog m a i x) (q : Prog m b j y) :
    Test m (max a b) (i+j+7) (fun z => x z ≤ y z) := fromDec ((p.pair q).act .le)
def ltW (p : Prog m a i x) (q : Prog m b j y) :
    Test m (max a b) (j+i+16) (fun z => x z < y z) :=
  (((q.leW p).neg).fit _ _ (by omega) le_rfl).congr (fun _ => not_le)
def eqW (p : Prog m a i x) (q : Prog m b j y) :
    Test m (max a b) (i+j+7+(j+i+7)+6) (fun z => x z = y z) :=
  (((p.leW q).and (q.leW p)).fit _ _ (by omega) le_rfl).congr (fun _ => le_antisymm_iff.symm)
end

section
variable {x y : Γ → ℕ}
def izero (m : Scale K W) (Γ : Type) : Prog m 0 3 (fun _ : Γ => (0 : ℕ)) := prim m .izero
def inc (p : Prog m a i x) : Prog m a (i+5) (fun z => x z + 1) := p.act .next
def dec (p : Prog m a i x) : Prog m a (i+5) (fun z => (x z).pred) := p.act .prev
def parity (p : Prog m a i x) : Prog m a (i+5) (fun z => x z % 2) := p.act .imod2
def eqN (p : Prog m a i x) (q : Prog m b j y) :
    Test m (max a b) (i+j+7) (fun z => x z = y z) := fromDec ((p.pair q).act .ieq)
def ltN (p : Prog m a i x) (q : Prog m b j y) :
    Test m (max a b) (i+j+7) (fun z => x z < y z) := fromDec ((p.pair q).act .ilt)
def leN (p : Prog m a i x) (q : Prog m b j y) :
    Test m (max a b) (j+i+16) (fun z => x z ≤ y z) :=
  (((q.ltN p).neg).fit _ _ (by omega) le_rfl).congr (fun _ => not_lt)
def val {n : ℕ} {x : Γ → Fin n} (p : Prog m a i x) :
    Prog m a (i+5) (fun z => (x z).val) := p.act .val
def first (m : Scale K W) (Γ : Type) (n : ℕ) :
    Prog m 0 3 (fun _ : Γ => (0 : Fin (n+1))) := prim m (.first n)
end
end LDMI.Prog
