import OI
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Block arrays, ordered tuples and polynomial tests

We place the distinguished vertex first (equivalently reverse every label
order in the last-vertex division proof). The remaining entries of an array
are the array on the successors. No symmetry of the blocks is imposed.
-/
noncomputable section
set_option autoImplicit false
namespace BoundedRank
open MvPolynomial

abbrev Row (d n : ℕ) := Fin n × Fin d
abbrev Entry (d n : ℕ) := Row d n × Row d n
abbrev Data (d n : ℕ) (F : Type*) := Entry d n → F
abbrev Poly (d n : ℕ) := MvPolynomial (Entry d n) ℤ
abbrev Inc (n m : ℕ) := Fin n ↪o Fin m

variable {d n m k : ℕ} {F : Type*}

def push (f : Fin n → Fin m) (p : Entry d n) : Entry d m :=
  ((f p.1.1,p.1.2),f p.2.1,p.2.2)

def pull (D : Data d m F) (f : Inc n m) : Data d n F := D ∘ push f

@[simp] theorem pull_comp (D : Data d m F) (f : Inc n m) (g : Inc k n) :
    pull (pull D f) g = pull D (g.trans f) := rfl

@[simp] theorem pull_refl (D : Data d m F) :
    pull D (OrderEmbedding.ofStrictMono _ (strictMono_id (α := Fin m))) = D := rfl

def incPlus (f : Inc n m) : Inc (n+1) (m+1) :=
  OrderEmbedding.ofStrictMono (Fin.cases 0 (fun i => (f i).succ)) <| by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simp
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
      | succ j => simpa using f.strictMono (Fin.succ_lt_succ_iff.mp hij)

@[simp] lemma incPlus_zero (f : Inc n m) : incPlus f 0 = 0 := rfl
@[simp] lemma incPlus_succ (f : Inc n m) (i : Fin n) :
    incPlus f i.succ = (f i).succ := rfl

variable [CommRing F]

def onData (D : Data d n F) : Poly d n →+* F := eval₂Hom (Int.castRingHom F) D

@[simp] lemma onData_X (D : Data d n F) (p : Entry d n) :
    onData D (X p) = D p := eval₂Hom_X' _ _ _

@[simp] lemma onData_C (D : Data d n F) (a : ℤ) :
    onData D (C a) = a := eval₂Hom_C _ _ _

def reindex (f : Inc n m) : Poly d n →+* Poly d m :=
  (rename (push f)).toRingHom

@[simp] theorem onData_reindex (D : Data d m F) (f : Inc n m) (p : Poly d n) :
    onData D (reindex f p) = onData (pull D f) p :=
  eval₂Hom_rename _ _ _ _

structure Test (d : ℕ) where
  arity : ℕ
  poly : Poly d arity

def Test.Lit (a : Test d) (D : Data d n F) (f : Inc a.arity n) : Prop :=
  onData (pull D f) a.poly ≠ 0

def Test.Uniform (a : Test d) (D : Data d n F) : Prop :=
  ∀ f g : Inc a.arity n, a.Lit D f ↔ a.Lit D g

-- The index set for all entries touching the distinguished first label.
abbrev Cell (d : ℕ) := Fin d ×ₗ Fin d
abbrev PairIx (d : ℕ) := Bool ×ₗ Cell d
abbrev Ray (d n : ℕ) := Cell d ⊕ₗ (Fin n ×ₗ PairIx d)
abbrev Exps (d n : ℕ) := Ray d n →₀ ℕ
abbrev Form (d n : ℕ) := MvPolynomial (Ray d n) (Poly d n)

def rayMap (f : Inc n m) (x : Ray d n) : Ray d m :=
  toLex <| Sum.map id (fun z => toLex (f (ofLex z).1, (ofLex z).2)) (ofLex x)

theorem rayMap_strict (f : Inc n m) : StrictMono (rayMap (d := d) f) := by
  intro u v hu
  change Sum.Lex (· < ·) (· < ·) (ofLex u) (ofLex v) at hu
  change Sum.Lex (· < ·) (· < ·) (Sum.map _ _ (ofLex u)) (Sum.map _ _ (ofLex v))
  generalize ofLex u = u' at *
  generalize ofLex v = v' at *
  cases hu with
  | inl h => exact Sum.Lex.inl h
  | sep a b => exact Sum.Lex.sep _ _
  | inr h =>
    apply Sum.Lex.inr
    simp only [Prod.Lex.toLex_lt_toLex]
    rw [Prod.Lex.lt_iff] at h
    simpa using h

def rayEmb (f : Inc n m) : Ray d n ↪o Ray d m :=
  OrderEmbedding.ofStrictMono (rayMap f) (rayMap_strict _)

def edge (x : Ray d n) : Entry d (n+1) :=
  match ofLex x with
  | Sum.inl a => ((0, (ofLex a).1), 0, (ofLex a).2)
  | Sum.inr z =>
    let i := (ofLex z).1
    let a := ofLex (ofLex z).2
    if a.1 then ((i.succ, (ofLex a.2).1), 0, (ofLex a.2).2)
    else ((0, (ofLex a.2).1), i.succ, (ofLex a.2).2)

lemma edge_map (f : Inc n m) (x : Ray d n) :
    edge (rayMap f x) = push (incPlus f) (edge x) := by
  unfold rayMap edge
  cases ofLex x with
  | inl t => rfl
  | inr t =>
    simp only [ofLex_toLex, Sum.map_inr]
    split_ifs <;> rfl

def starValue (D : Data d (n+1) F) : Form d n →+* F :=
  eval₂Hom (onData (pull D (Fin.succOrderEmb n))) (D ∘ edge)

def pack : Form d n →+* Poly d (n+1) :=
  eval₂Hom (reindex (Fin.succOrderEmb n)) (X ∘ edge)

theorem onData_pack (D : Data d (n+1) F) (p : Form d n) :
    onData D (pack p) = starValue D p := by
  have H : (onData D).comp pack = starValue D := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply, pack, starValue, eval₂Hom_C, onData_reindex]
    · intro x
      simp only [RingHom.comp_apply, pack, starValue, eval₂Hom_X', Function.comp_apply, onData_X]
  exact DFunLike.congr_fun H p

lemma pack_surj : Function.Surjective (pack (d := d) (n := n)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨C (C c), ?_⟩
    simp [pack, reindex]
  | add _ _ ha hb =>
    obtain ⟨p,rfl⟩ := ha
    obtain ⟨q,rfl⟩ := hb
    exact ⟨p+q,map_add _ _ _⟩
  | mul_X _ v h =>
    obtain ⟨p,rfl⟩ := h
    suffices ∃ t, pack (n := n) t = X v by
      obtain ⟨t,ht⟩ := this
      exact ⟨p*t,by rw [map_mul,ht]⟩
    rcases v with ⟨⟨i,a⟩,j,b⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact ⟨X (toLex (.inl (toLex (a,b)))),eval₂Hom_X' _ _ _⟩
      | succ j =>
        exact ⟨X (toLex (.inr (toLex (j,toLex (false,toLex (a,b)))))),eval₂Hom_X' _ _ _⟩
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        exact ⟨X (toLex (.inr (toLex (i,toLex (true,toLex (a,b)))))),eval₂Hom_X' _ _ _⟩
      | succ j =>
        refine ⟨C (X ((i,a),j,b)), ?_⟩
        rw [pack,eval₂Hom_C]
        exact rename_X _ _

end BoundedRank
