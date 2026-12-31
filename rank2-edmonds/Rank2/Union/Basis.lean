import Rank2.Union.Flat

/-! From projective row identifiers of a generating table to a normalized
system of equations on the columns. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

def Presents (H : (T → K) → Prop) (L : Matrix I T K) :=
  ∀ t, Must H t ↔ ∀ i, t.Holds (L.row i)

structure Picks (f : T → T) (R : Route m) : Prop where
  inSet : ∀ i ∈ R.live, R.root i ∈ R.live
  label : ∀ i ∈ R.live, f (R.root i) = f i
  same : ∀ i ∈ R.live, ∀ j ∈ R.live, f i = f j → R.root i = R.root j

def normalize (R : Route m) (p : T → K) : Flat m K :=
  ⟨R,fun i => p i / p (R.root i)⟩

variable {f : Line m → Line m} {piv : Line m → K} {R : Route m} {H : (Line m → K) → Prop}

theorem valid_of_picks (h : Picks f R) (hp : ∀ i, piv i ≠ 0 ↔ i ∈ R.live) :
    (normalize R piv).Valid where
  nz i := by
    simp only [normalize]
    constructor
    · intro he; exact (hp i).mp (fun hz => he (by rw [hz,zero_div]))
    · intro he
      exact div_ne_zero ((hp i).mpr he) ((hp _).mpr (h.inSet _ he))
  up i hi := h.same _ (h.inSet _ hi) i hi (h.label _ hi)
  one i hi := by
    simp only [normalize]
    rw [h.same _ (h.inSet _ hi) i hi (h.label _ hi)]
    exact div_self ((hp _).mpr (h.inSet _ hi))

theorem law_holds (h : Picks f R) (hp : ∀ i, piv i ≠ 0 ↔ i ∈ R.live)
    (hs : Shape Aᵀ piv f) (l : I) : (normalize R piv).In (A.row l) := by
  intro i
  by_cases hi : i ∈ R.live
  · have hn := (hp _).mpr (h.inSet _ hi)
    have he := (hs.rel i (R.root i) _ (div_ne_zero ((hp i).mpr hi) hn)).mpr
      ⟨(h.label _ hi).symm,(div_mul_cancel₀ _ hn).symm⟩
    exact he l
  · have hz : piv i = 0 := not_not.mp (mt (hp i).mp hi)
    have he : A l i = 0 := (hs.zero i).mp hz l
    simp [normalize,hz,he]

theorem normalize_iff (h : Picks f R) (hp : ∀ i, piv i ≠ 0 ↔ i ∈ R.live)
    (hs : Shape Aᵀ piv f) (he : Presents H A) (hc : Closed H) :
    (normalize R piv).In v ↔ H v := by
  constructor
  · intro hv
    apply hc
    intro t ht
    have hl : ∀ i, Aᵀ t.l i = t.c * Aᵀ t.r i := (he _).mp ht
    unfold Eqn.Holds
    by_cases hz : piv t.l = 0
    · rw [hv t.l]
      simp only [normalize,hz,zero_div,zero_mul]
      by_cases h₀ : t.c = 0
      · rw [h₀,zero_mul]
      have hr : piv t.r = 0 := (hs.zero _).mpr fun i =>
        (mul_eq_zero.mp ((hl i).symm.trans ((hs.zero _).mp hz i))).resolve_left h₀
      rw [hv t.r]
      simp [normalize,hr]
    · have h₀ : t.c ≠ 0 := fun h' => hz ((hs.zero _).mpr fun i => by rw [hl i,h',zero_mul])
      obtain ⟨hf,he'⟩ := (hs.rel _ _ _ h₀).mp hl
      have hr : piv t.r ≠ 0 := fun h' => hz (by rw [he',h',mul_zero])
      have hu := h.same _ ((hp _).mp hz) _ ((hp _).mp hr) hf
      rw [hv t.l,hv t.r]
      simp only [normalize,hu,he',mul_div_assoc,mul_assoc]
  · intro hv i
    have he' := (he ((normalize R piv).law i)).mpr (fun j => (law_holds h hp hs j).law i)
    exact he' v hv

end Rank2.Local
