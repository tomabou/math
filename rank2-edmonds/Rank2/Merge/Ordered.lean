import Rank2.Merge.Border

/-! Preserving an ordered matrix product. A separator selects the 00
entry between consecutive words. This lets the cost analysis use one
balanced product tree even for a table of charts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Fast Polynomial Code
variable {P : ℕ[X]}

abbrev Sq (r : ℕ) (F : Type) := Matrix (Fin (r+1)) (Fin (r+1)) F
def word {F : Type} [Monoid F] (f : Fin n → F) := (List.ofFn f).prod

section
variable {F I : Type} [CommRing F]

theorem group_word {D : Type} [Monoid D] (f : Fin (m*n) → D) :
    word f = word fun i : Fin m => word fun j : Fin n => f (finProdFinEquiv (i,j)) := by
  unfold word
  rw [List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply]
  congr 2
  funext j
  congr 1
  apply Fin.ext
  simp [Nat.mul_comm,Nat.add_comm]

theorem smul_word (a : F) (f : Fin n → Sq r F) :
    word (fun i => a • f i) = (a^n) • word f := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word,List.ofFn_succ,List.prod_cons] at ⊢
    rw [show (List.ofFn fun i : Fin n => a • f i.succ).prod = _
      from ih (fun i => f i.succ),Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_succ']
    rfl

theorem separateList (l : List I) (f : I → Sq r F) (p : I → F) (A : Sq r F) :
    (A*(l.map fun i => (Matrix.single 0 0 (p i) : Sq r F) * f i).prod) 0 0 =
      A 0 0 * (l.map fun i => p i * f i 0 0).prod := by
  induction l generalizing A with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← Matrix.mul_assoc,ih]
    have he : (A * ((Matrix.single 0 0 (p i) : Sq r F) * f i)) 0 0 = A 0 0 * (p i * f i 0 0) := by
      simp [Matrix.mul_apply,Matrix.single_apply,ite_and]
    rw [he,mul_assoc]

theorem separate (f : Fin m → Sq r F) (p : Fin m → F) :
    (word fun i => (Matrix.single 0 0 (p i) : Sq r F) * f i) 0 0 = ∏ i, p i * f i 0 0 := by
  have he := separateList (List.finRange m) f p 1
  rw [Matrix.one_mul,Matrix.one_apply_eq,one_mul,← List.ofFn_eq_map,← List.ofFn_eq_map,
    List.prod_ofFn] at he
  exact he

end

variable [DecidableEq K]

def nw (a : Chart 1 c u r K) (i : Fin u) : Sq r K[X] :=
  Matrix.of fun j k => numer a (i,j,k)

def cert (a : Chart 1 c u r K) := denom a.1 * word (nw a) 0 0

theorem nw_eval (a : Chart 1 c u r K) {x : K} (hx : Legal a.1 (fun _ => x)) :
    (word (nw a) 0 0).eval x =
      ((denom a.1).eval x)^u * ordered (entries a (fun _ => x)) 0 0 := by
  let ev : Sq r K[X] →+* Sq r K := (evalRingHom x).mapMatrix
  let f : Fin u → Sq r K := fun i => Matrix.of fun j k => entries a (fun _ => x) (i,j,k)
  have hf : ev ∘ nw a = fun i => (denom a.1).eval x • f i := by
    funext i
    ext j k
    exact numer_at a (i,j,k) hx
  change ev (List.ofFn (nw a)).prod 0 0 = _
  rw [map_list_prod,List.map_ofFn,hf]
  change word (fun i => (denom a.1).eval x • f i) 0 0 = _
  rw [smul_word,Matrix.smul_apply,smul_eq_mul,word,List.ofFn_eq_map]
  rfl

theorem cert_ne (a : Chart 1 c u r K) (h : Nonzero a.2.1) : cert a ≠ 0 := by
  let x := a.1.1 0
  have he : (fun _ : Fin 1 => x) = a.1.1 := funext fun j => by rw [Fin.eq_zero j]
  have hl : Holds a (fun _ => x) := he.symm ▸ holds_self a h
  have hd := (denom_legal a.1 x).mpr hl.1
  have hp : (cert a).eval x ≠ 0 := by
    rw [cert,eval_mul,nw_eval a hl.1]
    exact mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ hd) hl.2)
  intro he'
  exact hp (by rw [he',eval_zero])

theorem cert_ok (a : Chart 1 c u r K) {x : K} (hx : (cert a).eval x ≠ 0) :
    Holds a (fun _ => x) := by
  rw [cert,eval_mul] at hx
  have hl := (denom_legal a.1 x).mp (left_ne_zero_of_mul hx)
  rw [nw_eval _ hl] at hx
  exact ⟨hl,right_ne_zero_of_mul (right_ne_zero_of_mul hx)⟩

end Rank2.Merge
