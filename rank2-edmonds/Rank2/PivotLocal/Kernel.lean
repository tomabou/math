import Rank2.Online.Address
import Rank2.PivotLocal.State

/-! The charged kernels used for one low-rank update. Matrix products
are allowed only with an explicit bound on their inner dimension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.PivotLocal
open Online (Address)
open Large Matrix Run Code Large.Scheme Transfer

structure Kernel (N s w H G : ℕ) where
  small : s ≤ N
  pos : 0 < N
  area : 13*(N*N) ≤ w
  mm : ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Address I] [Address J] [Address S], MM.Product I J S
  solve : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J], Elim.Solve I J
  product : ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Address I] [Address J] [Address S],
    Fintype.card I ≤ N → Fintype.card J ≤ N → Fintype.card S ≤ s →
      MM.Valid (mm (I := I) (J := J) (S := S)) w H
  elim : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J],
    Fintype.card I ≤ s → Fintype.card J ≤ s →
      Elim.Gauss (solve (I := I) (J := J)) w (4*N) G

namespace Kernel
variable {N s w H G k j : ℕ} {I J S U V K : Type}
  [Fintype I] [Fintype J] [Fintype S] [Fintype U] [Fintype V]
  [Field K] [DecidableEq K] {g : Gauge K} {W : Wire} {x : W K}
  {b : ℕ}

/-- A named resource unit, with value and peak proved together. -/
def Done (_m : Kernel N s w H G) (g : Gauge K) (b : ℕ) (x : W K)
    (p : Code W (Mat I J)) (A : Matrix I J K) (k : ℕ) : Prop :=
  Expr g p x A (k*w) (roof N H G b k)

def times [Address I] [Address J] [Address S] (m : Kernel N s w H G) (p : Code W (Mat I J)) (q : Code W (Mat J S)) :=
  Code.call m.mm p q

def pinv [Address I] [Address J] (m : Kernel N s w H G) (p : Code W (Mat I J)) :=
  (p.seq m.solve).seq .snd

variable {m : Kernel N s w H G} {p : Code W (Mat I J)} {A : Matrix I J K}

omit [Fintype I] [Fintype J] in
theorem Done.start (m : Kernel N s w H G) (h : Reads g p x A 0 0) (ha : Small g b A) :
    m.Done g b x p A 0 :=
  ⟨h.weaken (Nat.zero_le _) (Nat.zero_le _),ha⟩

omit [Fintype I] [Fintype J] in
theorem Done.atMost (hp : m.Done g b x p A j) (h : j ≤ k) : m.Done g b x p A k :=
  Expr.weaken hp (Nat.mul_le_mul_right _ h) (roof_mono _ _ _ _ h)

omit [Fintype I] [Fintype J] in
theorem Done.expr (hp : m.Done g b x p A j) : Expr g p x A (j*w) (roof N H G b j) := hp

theorem Done.mul [Address I] [Address J] [Address S] {q : Code W (Mat J S)} {B : Matrix J S K}
    (hp : m.Done g b x p A j) (hq : m.Done g b x q B k)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ s) (hs : Fintype.card S ≤ N) :
    m.Done g b x (m.times p q) (A*B) (j+k+1) := by
  have hv := hp.expr.mul hq.expr (m.product hi hs hj) hi (hj.trans m.small) hs
  apply hv.weaken
  · rw [Nat.succ_mul (j+k),Nat.add_mul j k]
  · rw [roof,raiseH,prodH,prodH]
    have h₁ := roof_mono N H G b (Nat.le_add_right j k)
    have h₂ := roof_mono N H G b (Nat.le_add_left k j)
    have h₃ := Nat.mul_le_mul_right (N*N) h₁
    have h₄ := Nat.mul_le_mul_right (N*N) h₂
    unfold vol
    omega

theorem Done.sub {q : Code W (Mat I J)} {B : Matrix I J K}
    (hp : m.Done g b x p A j) (hq : m.Done g b x q B k)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    m.Done g b x (minus p q) (A-B) (j+k+1) := by
  have hv := hp.expr.sub hq.expr m.pos hi hj
  apply hv.weaken
  · rw [Nat.succ_mul (j+k),Nat.add_mul j k]; exact Nat.add_le_add_left m.area _
  · rw [roof,raiseH]
    have := roof_mono N H G b (Nat.le_add_right j k)
    have := roof_mono N H G b (Nat.le_add_left k j)
    omega

theorem Done.add {q : Code W (Mat I J)} {B : Matrix I J K}
    (hp : m.Done g b x p A j) (hq : m.Done g b x q B k)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    m.Done g b x (plus p q) (A+B) (j+k+1) := by
  have hv := Code.call_meets hp.expr.1 hq.expr.1
    (Cache.plus_meets hp.expr.2 hq.expr.2 m.pos hi hj)
  have hh : roof N H G b j + roof N H G b k + 3 ≤ roof N H G b (j+k+1) := by
    rw [roof,raiseH]
    have := roof_mono N H G b (Nat.le_add_right j k)
    have := roof_mono N H G b (Nat.le_add_left k j)
    omega
  refine ⟨hv.weaken ?_ (by omega), fun i l =>
    (height_add (hp.expr.2 i l) (hq.expr.2 i l)).trans hh⟩
  rw [Nat.succ_mul (j+k),Nat.add_mul j k]; exact Nat.add_le_add_left m.area _

theorem Done.take {f : U → I} {q : V → J}
    (hp : m.Done g b x p A j) (hu : Fintype.card U ≤ N) (hv : Fintype.card V ≤ N) :
    m.Done g b x (p.seq (Code.getRows f q)) (A.submatrix f q) (j+1) := by
  have hr := Code.seq_meets hp.expr.1 (Code.getRows_meets g A f q m.pos hu hv)
  have hb := roof_mono N H G b (Nat.le_succ j)
  refine ⟨hr.weaken ?_ (max_le hb (Nat.zero_le _)),fun i l => (hp.expr.2 (f i) (q l)).trans hb⟩
  rw [Nat.succ_mul j]; exact Nat.add_le_add_left m.area _

theorem Done.tr (hp : m.Done g b x p A j)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    m.Done g b x (p.seq Code.tr) Aᵀ (j+1) := by
  have hr := Code.seq_meets hp.expr.1 (Code.tr_meets g A m.pos hi hj)
  have hb := roof_mono N H G b (Nat.le_succ j)
  refine ⟨hr.weaken ?_ (max_le hb (Nat.zero_le _)),hp.expr.2.transpose.mono hb⟩
  rw [Nat.succ_mul j]; exact Nat.add_le_add_left m.area _

theorem Done.pivot [Address I] [Address J] (hp : m.Done g b x p A j)
    (hi : Fintype.card I ≤ s) (hj : Fintype.card J ≤ s) :
    ∃ k Q, m.Done g b x (m.pinv p) Q (j+1) ∧ Elim.Pivot A k Q := by
  obtain ⟨k,Q,hr,hq⟩ := m.elim hi hj K g _ A hp.expr.2
  have hs : Meets ((Code.snd : Code (Elim.Answer I J) _).run (height g) (k,Q)) Q 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨k,Q,⟨(Code.seq_meets (Code.seq_meets hp.expr.1 hr) hs).weaken ?_ ?_,
    (hq.small hp.expr.2 (hi.trans m.small)).mono ?_⟩,hq⟩
  · rw [Nat.succ_mul,Nat.add_zero]
  · rw [roof,raiseH]; omega
  · rw [roof,raiseH]; omega

variable {T : Type} [Fintype T] [DecidableEq T] {W₀ : Wire}
  {C X D : Matrix T T K} {c : Code W (Mat T T)}

theorem ident_ok (m : Kernel N s w H G) (g : Gauge K) (b : ℕ) (x : W₀ K)
    (h : Fintype.card T ≤ N) :
    m.Done g b x (ident T) (1 : Matrix T T K) 1 := by
  have hr : ∀ i j : T,
      Meets ((Code.lit (A := W₀) (decide (i = j))).run (height g) x)
        ((1 : Matrix T T K) i j) 1 2 := by
    intro i j
    by_cases he : i = j
    · subst j; simpa [Code.run,Meets,Run.step] using height_one g
    · simpa [Code.run,Meets,Run.step,he] using height_zero g
  have hs : Small g 2 (1 : Matrix T T K) := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact height_one g
    · exact height_zero g
  have hh : 2 ≤ roof N H G b 1 := by rw [roof,raiseH]; omega
  exact ⟨(matrix_meets hr).weaken (by rw [one_mul]; exact
    (Code.area m.pos h h (by decide)).trans m.area) hh,hs.mono hh⟩

variable [Address T]

theorem Done.inverse (hp : m.Done g b x c C k) (ht : Fintype.card T ≤ s) (hu : IsUnit C) :
    m.Done g b x (m.pinv c) C⁻¹ (k+1) := by
  obtain ⟨_,Q,hQ,hq⟩ := hp.pivot ht ht
  have hv := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he := congrArg (fun A => C⁻¹*A*C⁻¹) hq.exact
  simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hv,Matrix.mul_one] at he
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hv,Matrix.one_mul] at he
  exact he ▸ hQ

def resolvent (m : Kernel N s w H G) (c x : Code W₀ (Mat T T)) :=
  m.times x (m.pinv (Scheme.minus (ident T) (m.times c x)))

theorem resolvent_ok {u : Code W (Mat T T)} (hc : m.Done g b x c C j)
    (hx : m.Done g b x u X k) (ht : Fintype.card T ≤ s) (hs : Resolves C X D) :
    m.Done g b x (m.resolvent c u) D (k+(1+(j+k+1)+1+1)+1) := by
  have ht' := ht.trans m.small
  have hv := ((ident_ok m g b x ht').sub (hc.mul hx ht' ht ht') ht' ht').inverse ht hs.regular
  rw [← hs.res_eq]
  exact hx.mul hv ht' ht ht'

end Kernel
end Rank2.PivotLocal
