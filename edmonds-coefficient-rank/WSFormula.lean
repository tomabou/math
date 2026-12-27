import BDArray
import Model
import ModelPoly

/-!
# Fixed observation polynomials as scalar formulas

Each fixed integer polynomial is compiled to a finite expression before
the field and input dimensions are supplied. Constants use zero, one,
negation and addition only. No instruction evaluates a whole polynomial.
-/

set_option autoImplicit false
noncomputable section

namespace BoundedRank.WS

inductive Formula (d k : ℕ) where
  | zero
  | one
  | coord (i : Entry d k)
  | neg (u : Formula d k)
  | add (u v : Formula d k)
  | mul (u v : Formula d k)

namespace Formula
variable {d k : ℕ}

def poly : Formula d k → Poly d k
  | .zero => 0
  | .one => 1
  | .coord i => MvPolynomial.X i
  | .neg u => -u.poly
  | .add u v => u.poly + v.poly
  | .mul u v => u.poly * v.poly

open MvPolynomial in
theorem represents (p : Poly d k) : ∃ e : Formula d k, e.poly = p := by
  have nat (n : ℕ) : ∃ e : Formula d k, e.poly = C (n : ℤ) := by
    induction n with
    | zero => exact ⟨.zero, by simp [poly]⟩
    | succ n ih =>
      obtain ⟨e,he⟩ := ih
      exact ⟨.add e .one, by simp [poly,he]⟩
  induction p using MvPolynomial.induction_on with
  | C z =>
    cases z with
    | ofNat n => exact nat n
    | negSucc n =>
      obtain ⟨e,he⟩ := nat (n+1)
      exact ⟨.neg e, by rw [poly, he, ← map_neg]; rfl⟩
  | add p q hp hq =>
    obtain ⟨e,he⟩ := hp
    obtain ⟨f,hf⟩ := hq
    exact ⟨.add e f, by rw [poly,he,hf]⟩
  | mul_X p i hp =>
    obtain ⟨e,he⟩ := hp
    exact ⟨.mul e (.coord i), by rw [poly,poly,he]⟩

/-- The choice depends only on the integer polynomial from the fixed budget. -/
def ofPoly (p : Poly d k) : Formula d k := (represents p).choose

@[simp] theorem poly_ofPoly (p : Poly d k) : (ofPoly p).poly = p :=
  (represents p).choose_spec

/-- R bounds one indexed read, H the height of one entry. -/
def cost (R H : ℕ) : Formula d k → ℕ
  | .zero | .one => 1
  | .coord _ => R+H
  | .neg u => cost R H u + cost R H u + 1
  | .add u v | .mul u v =>
    cost R H u + cost R H v + cost R H u + cost R H v + 1

variable {X F : Type} [Field F] [Height F] {R H : ℕ}

lemma height_bound (e : Formula d k) (R : ℕ) {D : Data d k F}
    (h : ∀ i, ht (D i) ≤ H) :
    ht (onData D e.poly) ≤ e.cost R H := by
  induction e with
  | zero | one => simp [poly,cost]
  | coord i => simpa [poly,cost] using (h i).trans (Nat.le_add_left H R)
  | neg u hu => rw [poly,map_neg,ht_neg,cost]; omega
  | add u v hu hv =>
    rw [poly,map_add,cost]
    exact (ht_add _ _).trans (by omega)
  | mul u v hu hv =>
    rw [poly,map_mul,cost]
    exact (ht_mul _ _).trans (by omega)

def cert [Carrier F X] {P : X → Prop} {D : X → Data d k F}
    (e : Formula d k) (read : ∀ i, Cert F P (fun x => D x i) R)
    (h : ∀ x, P x → ∀ i, ht (D x i) ≤ H) :
    Cert F P (fun x => onData (D x) e.poly) (e.cost R H) := by
  have small (u : Formula d k) (x : X) (hx : P x) :
      ht (onData (D x) u.poly) ≤ u.cost R H := height_bound u R (h x hx)
  induction e with
  | zero => exact Cert.zero.congr (fun _ _ => by simp [poly])
  | one => exact Cert.one.congr (fun _ _ => by simp [poly])
  | coord i =>
    exact ((read i).weaken (Nat.le_add_right R H)).congr (fun _ _ => by simp [poly])
  | neg u hu =>
    exact (hu.neg (small u)).congr (fun _ _ => by rw [poly,map_neg])
  | add u v hu hv =>
    exact (hu.add hv (small u) (small v)).congr (fun _ _ => by rw [poly,map_add])
  | mul u v hu hv =>
    exact (hu.mul hv (small u) (small v)).congr (fun _ _ => by rw [poly,map_mul])

theorem pbound_cost {s r h : X → ℕ} (e : Formula d k)
    (hr : PBound s r) (hh : PBound s h) :
    PBound s (fun x => e.cost (r x) (h x)) := by
  induction e with
  | zero | one => exact .const 1
  | coord i => exact hr.add hh
  | neg u hu => exact (hu.add hu).add (.const 1)
  | add u v hu hv | mul u v hu hv => exact (((hu.add hv).add hu).add hv).add (.const 1)

end Formula
end BoundedRank.WS
