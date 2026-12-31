import Rank2.Large.SetOps
import Rank2.Large.PartRows

/-! Start one row panel by a full elimination. This is incurred only
once per panel. Subsequent rechecks on the same panel use rank-one
pivots only for the newly moved labels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Chunks
open Matrix Finset Module Submodule Run Code Scheme

variable {m n w b N H G : ℕ} {I U T K : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype U] [Online.Address U] [Fintype T] [Online.Address T] {g : Gauge K}
  {L : Matrix I T K} {A : Matrix U T K}
  {f : I ↪ Fin n × U} {c : Fin n} {S D : Finset T} {J : Finset U}
  {P : Matrix U U K}

variable [DecidableEq U] [DecidableEq T]

def beginAt (k : Scheme N w H G) (S : Finset T) :
    Flow (Mat U T) (Mat U T) (Finset U) :=
  let l : Code (Mat U T) (Mat U S) := .seq .arg (getRows id (↑))
  let q := k.pinv l
  (nonzeroCols.runOn q).post fun _ =>
    Scheme.minus .arg (k.times l (k.times q .arg))

omit [DecidableEq T] in
theorem begin_ok (k : Scheme N w H G) (ha : Small g b A)
    (hu : Fintype.card U ≤ N) (ht : Fintype.card T ≤ N) (S : Finset T) :
    ∃ J P, Chart P J (space A S) ∧
      Flow.Holds (beginAt k S) (height g) A (P*A) J (9*w) (roof N H G b 6) := by
  have hs := (Fintype.card_coe S).le.trans ((card_le_univ S).trans ht)
  have h₁ : k.Done g b A (.arg : Code (Mat U T) _) A 0 :=
    Done.start _ ⟨rfl,le_rfl,le_rfl⟩ ha
  have h₂ : k.Done g b A (Code.seq .arg (getRows id ((↑) : S → T)) : Code (Mat U T) _) (pick A S) 1 :=
    h₁.take (f := id) (q := ((↑) : S → T)) hu hs
  obtain ⟨r,Q,hQ,hq⟩ := h₂.pivot hu hs
  have h₃ := (nonzeroCols_ok k g Q hs hu).runOn hQ.expr.1
  have h₄ := h₁.sub (h₂.mul (hQ.mul h₁ hs hu ht) hu hs ht) hu ht
  have hh := roof_mono N H G b (show 1+1 ≤ 6 by decide)
  refine ⟨pinSet Qᵀ,1-pick A S * Q,?_,?_⟩
  · rw [space_range]; exact pin_chart hq
  · rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
    exact Flow.Holds.weaken (Flow.Holds.post h₃ (h₄.atMost (k := 6) (by decide)).expr.1) (by omega) (by omega)

def start (k : Scheme N w H G) (f : I ↪ Fin n × U) (c : Fin n) (S : Finset T) :
    Flow (Mat I T) (Mat U T) (Finset U) :=
  (beginAt k S).pre (partCode f c)

omit [DecidableEq T] in
theorem start_ok (k : Scheme N w H G) (f : I ↪ Fin n × U) (c : Fin n) (hl : Small g b L)
    (hb : 2 ≤ b) (hu : Fintype.card U ≤ N) (ht : Fintype.card T ≤ N) (S : Finset T) :
    ∃ J P, Chart P J (space (part f c L) S) ∧
      Flow.Holds (start k f c S) (height g) L (P*part f c L) J (10*w) (roof N H G b 6) := by
  obtain ⟨J,P,hc,hw⟩ := begin_ok k (part_small hl hb f c) hu ht S
  have ha := ((partWork_le k.pos hu ht).trans k.area)
  have hh : b ≤ roof N H G b 6 := roof_mono N H G b (Nat.zero_le 6)
  exact ⟨J,P,hc,(hw.pre (partCode_ok f c g L)).weaken (by omega) (by omega)⟩

def extend (S D : Finset T) (J : Finset U) :
    Flow (Mat U T) (Mat U T) (Finset U) :=
  (PutMask.difference D S).bind fun t => Dense.run univ t J

def update (U T : Type) [Fintype U] [Online.Address U] [Fintype T] [Online.Address T] (d : ℕ) :=
  Fintype.card T*22 + d*Dense.cost (Fintype.card U) (Fintype.card T)

theorem extend_ok (ha : Small g b A) (hu : Fintype.card U ≤ N) (ht : Fintype.card T ≤ N)
    (hp : Chart P J (space A S)) (hs : S ⊆ D) :
    ∃ J' P', Chart P' J' (space A D) ∧
      Flow.Holds (extend S D J) (height g) (P*A) (P'*A) J'
        (update U T (D.card-S.card)) (Dense.peak N b) := by
  obtain ⟨J',P',_,hh,hw⟩ := Dense.all_ok ha hu ht hp hs
  exact ⟨J',P',hh,Flow.Holds.weaken (b' := Dense.peak N b)
    (Flow.Holds.bind (f := fun l => Dense.run univ l J)
      (PutMask.difference_ok (W := Mat U T) D S (height g) (P*A)) hw) le_rfl (by simp only [Nat.zero_max,le_refl])⟩

end Rank2.Large.Chunks
