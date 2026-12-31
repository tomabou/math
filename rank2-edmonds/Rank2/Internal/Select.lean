import Rank2.Internal.Fixed
import Rank2.Internal.Probe
import Rank2.Internal.Active

/-! At most 9(m²+4m+1)+1 distinct field elements per coordinate suffice
to find a regular center satisfying the active criterion. The numerical
objective uses only the two endpoint vectors, the interaction minors,
and one extra flag for regularity. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Pencil Transfer

variable {K : Type} [Field K] {m d : ℕ} {z : Fin d → K} {u t : Fin m → K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {s : Support m}

abbrev Check (m : ℕ) := Unit ⊕ (Line m ⊕ (Line m ⊕ (Fin m × Fin m)))

def tests (a : Left m K) (C : Mid m K) (b : Right m K) (s : Support m) (t : Fin m → K) :
    Check m → Pol m K
  | .inl _ => den C s t
  | .inr (.inl i) => lPoly a C s t () i
  | .inr (.inr (.inl i)) => rPoly C b s t i ()
  | .inr (.inr (.inr (i,j))) => wedgePoly C b s t i j

def readings (a : Left m K) (C : Mid m K) (b : Right m K) : Check m → K
  | .inl _ => 1
  | .inr (.inl i) => a () i
  | .inr (.inr (.inl i)) => b i ()
  | .inr (.inr (.inr (i,j))) => wedge C b i j

def result (a : Left m K) (C S : Mid m K) (b : Right m K) :=
  readings (moveL C S a) (advance C S) (moveR C S b)

theorem tests_degree (i : Fin m) (k : Check m) : Bdeg i (tests a C b s t k) 9 := by
  rcases k with _|k|k|⟨k,l⟩
  · exact (den_degree i C s t).mono (by decide)
  · exact (lPoly_degree i _ _).mono (by decide)
  · exact (rPoly_degree i _ _).mono (by decide)
  · exact wedgePoly_degree i

theorem tests_eval (h : Resolves C (scales (deltaPoint s t u)) S) (k : Check m) :
    MvPolynomial.eval u (tests a C b s t k) = 0 ↔ result a C S b k = 0 := by
  have hd : MvPolynomial.eval u (den C s t) ≠ 0 := by
    rw [den_eval]
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp h.regular)
  let f := RingHom.id K
  have hh : Resolves (C.map f) (scales (deltaPoint s t u)) S := h
  rcases k with _|k|k|⟨k,l⟩
  · simp only [tests,result,readings,hd,one_ne_zero]
  · have e : MvPolynomial.eval u (lPoly a C s t () k) =
        MvPolynomial.eval u (den C s t) * moveL C S a () k :=
      congrFun (congrFun (lPoly_map (a := a) (coeff_eval u) (scale_eval s t u) hh) ()) k
    rw [tests,e,mul_eq_zero]
    exact or_iff_right hd
  · have e : MvPolynomial.eval u (rPoly C b s t k ()) =
        MvPolynomial.eval u (den C s t) * moveR C S b k () :=
      congrFun (congrFun (rPoly_map (b := b) (coeff_eval u) (scale_eval s t u) hh) k) ()
    rw [tests,e,mul_eq_zero]
    exact or_iff_right hd
  · rw [tests,wedgePoly_map (coeff_eval u) (scale_eval s t u) hh,mul_eq_zero]
    exact or_iff_right (pow_ne_zero _ hd)

theorem ideal_point (a : Left m K) (C : Mid m K) (b : Right m K) (s : Support m)
    (t : Fin m → K) (hz : Function.Injective z) (hd : (m*m+4*m+1)*9 < d) :
    ∃ (c : Fin m → Fin d) (S : Mid m K), Resolves C (scales (deltaPoint s t (z ∘ c))) S ∧
      ∀ k, result a C S b k = 0 → tests a C b s t k = 0 := by
  have hcard : Fintype.card (Check m) = m*m+4*m+1 := by
    simp [Check,Line]; ring
  obtain ⟨c,hc⟩ := probe_grid (tests a C b s t) tests_degree hz (by rw [hcard]; exact hd)
  have he : MvPolynomial.eval (z ∘ c) (den C s t) ≠ 0 :=
    fun hu => den_ne_zero C s t (hc (.inl ()) hu)
  have hr := of_regular (regular_eval he)
  exact ⟨c,_,hr,fun k hk => hc _ ((tests_eval hr k).mpr hk)⟩

def Maximizes (a : Left m K) (C S : Mid m K) (b : Right m K) (s : Support m)
    (t : Fin m → K) (z : Fin d → K) : Prop :=
  ∀ (c : Fin m → Fin d) (T : Mid m K), Resolves C (scales (deltaPoint s t (z ∘ c))) T →
    (live (result a C T b)).card ≤ (live (result a C S b)).card

theorem Maximizes.ideal (h : Maximizes a C S b s t z)
    (hr : Resolves C (scales (deltaPoint s t u)) S)
    (hz : Function.Injective z) (hd : (m*m+4*m+1)*9 < d) :
    ∀ k, result a C S b k = 0 → tests a C b s t k = 0 := by
  obtain ⟨c,T,ht,hh⟩ := ideal_point a C b s t hz hd
  have he (k) (hk : result a C T b k = 0) : result a C S b k = 0 := by
    apply (tests_eval hr k).mp
    rw [hh k hk,map_zero]
  exact fun k hk => hh k (live_eq_zero _ _ he (h c T ht) k hk)


def Ideal (a : Left m K) (C S : Mid m K) (b : Right m K) (s : Support m)
    (t : Fin m → K) : Prop := ∀ k, result a C S b k = 0 → tests a C b s t k = 0

theorem Ideal.keeps (h : Ideal a C S b s t) (k : Check m) (hk : result a C S b k = 0) :
    readings a C b k = 0 := by
  have he : Resolves C (scales (deltaPoint s t t)) 0 := by
    have hz : scales (deltaPoint s t t) = 0 := by
      ext i j
      by_cases e : i = j <;> simp [scales,deltaPoint,masked,e]
    rw [hz]; exact Transfer.zero C
  have hv := (tests_eval (a := a) (b := b) he k).mp (by rw [h k hk,map_zero])
  simpa [result,moveL,advance,moveR] using hv

theorem Ideal.active (h : Ideal a C S b s t) (ha : Active a b s) :
    Active (moveL C S a) (moveR C S b) s := by
  intro i hi
  constructor
  · intro he
    apply (ha i hi).1
    ext r p
    cases r
    exact h.keeps (.inr (.inl (i,p))) (congrFun (congrFun he ()) p)
  · intro he
    apply (ha i hi).2
    ext p r
    cases r
    exact h.keeps (.inr (.inr (.inl (i,p)))) (congrFun (congrFun he p) ())

theorem Ideal.persistent (h : Ideal a C S b s t) {x : Fin m → K}
    (hx : Supported s x) (hr : Resolves C (scales x) S) :
    Persistent (advance C S) (moveR C S b) s := by
  intro i j _ _ _ he
  have hz : wedgePoly C b s t i j = 0 := h (.inr (.inr (.inr (i,j)))) he
  exact (fixedZero_iff_poly.mpr hz).shift hx hr

theorem Ideal.criterion (h : Ideal a C S b s t) {x : Fin m → K} (hx : Supported s x)
    (hr : Resolves C (scales x) S) (ha : Active a b s) :
    Vanishes a C b s t ↔ a*S*b = 0 ∧
      Local (moveL C S a) (advance C S) (moveR C S b) s := by
  rw [← vanishes_iff_local (t := t) (h.active ha) (h.persistent hx hr)]
  exact ⟨fun hv => ⟨hv.atPoint x hx hr,hv.shift le_rfl hx hr t⟩,
    fun h' => vanishes_of_shift hx hr h'.1 h'.2⟩

end Rank2.Internal
