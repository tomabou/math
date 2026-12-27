import BDLead

/-! # One step of division in a star, using integral coefficients only -/
set_option autoImplicit false
noncomputable section
namespace BoundedRank
open MvPolynomial MonomialOrder

variable {d n m : ℕ}

def cancelAt (p q : Form d n) (a : Exps d n) : Form d n :=
  C (coeff a q) * p - monomial (lex.degree p - a) (lex.leadingCoeff p) * q

theorem lower_of_cancel {p q : Form d n} {a : Exps d n}
    (h : a ≤ lex.degree p) (g : toLex (lex.degree q) ≤ toLex a)
    (hn : cancelAt p q a ≠ 0) :
    toLex (lex.degree (cancelAt p q a)) < toLex (lex.degree p) := by
  classical
  let c := coeff a q
  let b := lex.degree p - a
  have ba : b+a=lex.degree p := tsub_add_cancel_of_le h
  let t : Form d n := monomial b (lex.leadingCoeff p)
  have ht : lex.toSyn (lex.degree t) ≤ lex.toSyn b := degree_monomial_le _
  have hg : lex.toSyn (lex.degree q) ≤ lex.toSyn a := g
  have hl : lex.toSyn (lex.degree (C c * p)) ≤ lex.toSyn (lex.degree p) := by
    apply le_trans (degree_mul_le (m := lex))
    rw [degree_C, zero_add]
  have hr : lex.toSyn (lex.degree (t * q)) ≤ lex.toSyn (lex.degree p) := by
    apply le_trans (degree_mul_le (m := lex))
    rw [map_add, ←ba, map_add]
    exact add_le_add ht hg
  have w : lex.toSyn (lex.degree (cancelAt p q a)) ≤ lex.toSyn (lex.degree p) :=
    le_trans (degree_sub_le (m := lex)) (max_le hl hr)
  change lex.toSyn _ < lex.toSyn _
  apply lt_of_le_of_ne w
  intro he
  have hz := (coeff_degree_ne_zero_iff (m := lex)).mpr hn
  rw [lex.toSyn.injective he] at hz
  change coeff (lex.degree p) (C c * p - t * q) ≠ 0 at hz
  have he₁ : coeff (lex.degree p) (C c * p) = c * lex.leadingCoeff p := by
    rw [coeff_C_mul]
    rfl
  have he₂ : coeff (lex.degree p) (t*q) = lex.leadingCoeff p * c := by
    have eq := coeff_mul_of_add_of_degree_le ht hg
    rw [ba] at eq
    rw [eq]
    simp [t,c,coeff_monomial]
  rw [coeff_sub,he₁,he₂,mul_comm,sub_self] at hz
  exact hz rfl

theorem lower_of_erase (p : Form d n) (h : p - lex.leadingTerm p ≠ 0) :
    toLex (lex.degree (p - lex.leadingTerm p)) < toLex (lex.degree p) := by
  apply lt_of_le_of_ne (degree_sub_leadingTerm_le (m := lex) p)
  intro he
  have w := (coeff_degree_ne_zero_iff (m := lex)).mpr h
  rw [lex.toSyn.injective he] at w
  simp [leadingTerm,leadingCoeff,coeff_monomial] at w

structure Rule (d : ℕ) where
  prior : ℕ
  form : Form d prior

def Rule.lead (r : Rule d) : OI.Star d := record (lex.degree r.form)
def Rule.eqn (r : Rule d) : Test d := ⟨r.prior+1,pack r.form⟩
def Rule.guard (r : Rule d) : Test d := ⟨r.prior,lex.leadingCoeff r.form⟩

variable {F : Type*} [CommRing F]

def Rule.Valid (r : Rule d) (D : Data d (r.prior+1) F) : Prop :=
  starValue D r.form = 0 ∧
  onData (pull D (Fin.succOrderEmb r.prior)) (lex.leadingCoeff r.form) ≠ 0

def Rule.Holds (r : Rule d) (D : Data d n F) : Prop :=
  ∀ f : Inc (r.prior+1) n, r.Valid (pull D f)

def Rule.Somewhere (r : Rule d) (D : Data d n F) : Prop :=
  ∃ f : Inc (r.prior+1) n, r.Valid (pull D f)

theorem Rule.Holds.pullback {r : Rule d} {D : Data d n F} (h : r.Holds D) (f : Inc m n) :
    r.Holds (pull D f) := fun g => h (g.trans f)

theorem Rule.Somewhere.pushforward {r : Rule d} {D : Data d n F} {f : Inc m n}
    (h : r.Somewhere (pull D f)) : r.Somewhere D := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g.trans f,hg⟩

theorem Rule.Somewhere.everywhere {r : Rule d} {D : Data d n F}
    (h : r.Somewhere D) (he : r.eqn.Uniform D) (hg : r.guard.Uniform D) : r.Holds D := by
  obtain ⟨g,z,nz⟩ := h
  intro f
  constructor
  · have u := he f g
    unfold Test.Lit Rule.eqn at u
    simp only [onData_pack] at u
    by_contra bad
    exact (u.mp bad) z
  · exact (hg ((Fin.succOrderEmb _).trans g) ((Fin.succOrderEmb _).trans f)).mp nz

theorem cancelAt_eval (p : Form d n) (r : Rule d) (D : Data d (n+1) F)
    (ok : r.Holds D) (f : Inc r.prior n) :
    starValue D (cancelAt p (expand f r.form) (expandExps f (lex.degree r.form))) =
    onData (pull (pull D (incPlus f)) (Fin.succOrderEmb r.prior))
      (lex.leadingCoeff r.form) * starValue D p := by
  rw [cancelAt,map_sub,map_mul,map_mul,expand_at,(ok (incPlus f)).1,mul_zero,sub_zero,
    expand_coeff]
  congr 1
  rw [starValue,eval₂Hom_C,onData_reindex]
  rfl

end BoundedRank
