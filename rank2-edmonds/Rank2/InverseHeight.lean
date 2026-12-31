import Rank2.Origin

/-! Bounds on determinants and on the entries of a selected inverse.
They are semantic bounds, hence can reset the estimate after each pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Matrix

variable {I J U K : Type} [Field K] {g : Gauge K} {N b c : ℕ} {d : K}

theorem height_sub {x y : K} (hx : height g x ≤ b) (hy : height g y ≤ c) :
    height g (x-y) ≤ b+c+3 := by
  obtain ⟨d,hd⟩ := Fits.of_height hx
  obtain ⟨e,he⟩ := Fits.of_height hy
  have he' := he.scale hd.1 hd.2.1
  rw [mul_comm, Nat.add_comm] at he'
  exact ((hd.scale he.1 he.2.1).sub he').height_le

theorem Small.sub {A B : Matrix I J K} (ha : Small g b A) (hb : Small g c B) :
    Small g (b+c+3) (A-B) :=
  fun i j => height_sub (ha i j) (hb i j)

def vol (N b : ℕ) := b * (N*N)
def multH (N b c : ℕ) := vol N b + vol N c + N + 2
def detH (N b : ℕ) := b*N + N*N
def invH (N b : ℕ) := detH N (vol N b) + detH N (vol N b) + 2

variable [Fintype I] [Fintype J] [Fintype U]

theorem Small.panel {A : Matrix I J K} (ha : Small g b A)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    ∃ d, Panel g d (vol N b) A := by
  obtain ⟨d,hd⟩ := Panel.common ha
  exact ⟨d,hd.mono (Nat.mul_le_mul_left b (Nat.mul_le_mul hi hj))⟩

theorem Small.mul {A : Matrix I J K} {B : Matrix J U K} (ha : Small g b A) (hb : Small g c B)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hu : Fintype.card U ≤ N) :
    Small g (multH N b c) (A*B) := by
  obtain ⟨d,hd⟩ := ha.panel hi hj
  obtain ⟨e,he⟩ := hb.panel hj hu
  exact fun i j => ((hd.mul he).height_le i j).trans (by unfold multH; omega)

variable [DecidableEq I] {X : Matrix I I K}

theorem Panel.det (h : Panel g d b X) (hi : Fintype.card I ≤ N) :
    Fits g (d ^ Fintype.card I) (detH N b) X.det := by
  have hc : (Finset.univ : Finset (Equiv.Perm I)).card ≤ 2^(N*N) := by
    rw [Finset.card_univ,Fintype.card_perm,pow_mul]
    exact (Nat.factorial_le hi).trans ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
  have hd : ValidScale g (b*N) (d^Fintype.card I) :=
    (h.bound.pow _).mono (Nat.mul_le_mul_left b hi)
  rw [det_apply']
  refine Fits.sum (pow_ne_zero _ h.pos) hd ?_ hc
  intro σ
  have hp := Fits.prod Finset.univ fun i => h.entry (σ i) i
  rw [Finset.card_univ] at hp
  have hh := hp.mono (Nat.mul_le_mul_left b hi)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa [hs] using hh
  · simpa [hs] using hh.neg

theorem Panel.inverse (h : Panel g d b X) (hi : Fintype.card I ≤ N) (hx : X.det ≠ 0) :
    Small g (detH N b + detH N b + 2) X⁻¹ := by
  intro i j
  let e : I → K := Pi.single j 1
  have hu : Panel g d b (X.updateCol i e) := by
    refine ⟨h.pos,h.bound,?_⟩
    intro a l
    rw [Matrix.updateCol_apply]
    split
    · simp only [e, Pi.single_apply]
      split
      · exact Fits.one _ h.pos h.bound
      · exact Fits.zero _ h.pos h.bound
    · exact h.entry _ _
  have he : X⁻¹ i j = (X.updateCol i e).det / X.det := by
    have hm := congrFun (X.det_smul_inv_mulVec_eq_cramer e (isUnit_iff_ne_zero.mpr hx)) i
    rw [Matrix.cramer_apply] at hm
    apply (eq_div_iff hx).mpr
    rw [mul_comm, ← hm]
    simp [e]
  obtain ⟨_,hh⟩ := (hu.det hi).div (h.det hi)
  rw [he]
  exact hh.height_le

theorem Small.inverse (h : Small g b X) (hi : Fintype.card I ≤ N) (hx : X.det ≠ 0) :
    Small g (invH N b) X⁻¹ := by
  obtain ⟨_,hp⟩ := h.panel hi hi
  exact hp.inverse hi hx

end Rank2

namespace Rank2.Elim
open Matrix
variable {I J K : Type} [Field K] [Fintype I] [Fintype J] {g : Gauge K}
  {N b r : ℕ} {A : Matrix I J K} {P : Matrix J I K}

def schurH (N b : ℕ) := b + multH N (multH N b (invH N b)) b + 3

theorem Origin.small (h : Origin g N b A) : Small g (schurH N b) A := by
  obtain ⟨T,ft,dt,X,Y,Z,D,hn,hx,hX,hY,hZ,hD,rfl⟩ := h
  have ht : Fintype.card T ≤ N := by omega
  have hi : Fintype.card I ≤ N := by omega
  have hj : Fintype.card J ≤ N := by omega
  have hr := hZ.mul (hX.inverse ht hx) hi ht ht
  exact hD.sub (hr.mul hY hi ht hj)

theorem Pivot.small (hp : Pivot A r P) (ha : Small g b A) (hi : Fintype.card I ≤ N) :
    Small g (invH N b) P := by
  obtain ⟨f,q,h⟩ := hp
  have hr := (Fintype.card_le_of_embedding f).trans hi
  have hu := (ha.submatrix f q).inverse hr h.det
  rw [h.inverse] at hu
  have hz : height g 0 ≤ invH N b :=
    ((Fits.zero g (b := 0) (d := 1) one_ne_zero (ValidScale.one _)).height_le).trans (by unfold invH; omega)
  intro j i
  by_cases hj : j ∈ Set.range q
  · by_cases hi' : i ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hj
      obtain ⟨l,rfl⟩ := hi'
      exact hu a l
    · rw [h.offCol i hi']
      exact hz
  · rw [h.offRow j hj]
    exact hz

end Rank2.Elim
