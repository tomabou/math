import Rank2.Online.Address
import Rank2.Large.Flush
import Rank2.Large.Kernels

/-! A family of dense kernels with explicit budgets. One operation on
a small panel charges the full product bound, including the corresponding
case for copying, extracting or adding a panel. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Run Online

structure Scheme (N w H G : ℕ) where
  pos : 0 < N
  area : 13*(N*N) ≤ w
  mm : ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Address I] [Address J] [Address S], MM.Product I J S
  solve : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J], Elim.Solve I J
  product : ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Address I] [Address J] [Address S],
    Fintype.card I ≤ N → Fintype.card J ≤ N → Fintype.card S ≤ N →
      MM.Valid (mm (I := I) (J := J) (S := S)) w H
  elim : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J],
    Fintype.card I ≤ N → Fintype.card J ≤ N →
      Elim.Gauss (solve (I := I) (J := J)) w (4*N) G

namespace Scheme
variable {N w H G a b c k j z r : ℕ} {I J S D U V K : Type}
  [Fintype I] [Fintype J] [Fintype S] [Fintype U] [Fintype V]
  [Field K] [DecidableEq K] {g : Gauge K} {W : Wire} {x : W K}

def ofPowers (hm : Square r) (he : Eliminate r G) (hr : 13 ≤ r)
    (hk : k ≤ 4096) (hz : 9*k ≤ 4*z) :
    Scheme (r^k) (r^(z+2)) (r^(k+1)) (G*(4*r^k)) := by
  classical
  let mm : ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S] [Address I] [Address J] [Address S], MM.Product I J S :=
    fun {I J S} _ _ _ _ _ _ =>
      if h : Fintype.card I ≤ r^k ∧ Fintype.card J ≤ r^k ∧ Fintype.card S ≤ r^k then
        (hm k z hk hz I J S h.1 h.2.1 h.2.2).choose
      else Code.matrix fun _ _ => .lit false
  let ga : ∀ {I J : Type} [Fintype I] [Fintype J] [Address I] [Address J], Elim.Solve I J :=
    fun {I J} _ _ _ _ =>
      if h : Fintype.card I ≤ r^k ∧ Fintype.card J ≤ r^k then
        (he k z hk hz I J h.1 h.2).choose
      else .pair (.number 0) (Code.matrix fun _ _ => .lit false)
  have hr' : 0 < r := by omega
  refine ⟨Nat.pow_pos hr',?_,@mm,@ga,?_,?_⟩
  · have ht : 13 ≤ r^2 := hr.trans (Nat.le_self_pow (by decide) _)
    rw [← pow_add,pow_add r z 2,Nat.mul_comm 13]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hr' (by omega)) ht
  · intro I J S _ _ _ _ _ _ hi hj hs
    simp only [mm,dite_eq_left (show Fintype.card I ≤ r^k ∧ Fintype.card J ≤ r^k ∧
      Fintype.card S ≤ r^k from ⟨hi,hj,hs⟩)]
    exact (hm k z hk hz I J S hi hj hs).choose_spec
  · intro I J _ _ _ _ hi hj
    simp only [ga,dite_eq_left (show Fintype.card I ≤ r^k ∧ Fintype.card J ≤ r^k from ⟨hi,hj⟩)]
    exact (he k z hk hz I J hi hj).choose_spec

def raiseH (N H G b : ℕ) :=
  prodH N H b b + invH N b + Elim.limit (4*N) b G + b+b+5

def roof (N H G b : ℕ) : ℕ → ℕ
  | 0 => b
  | k+1 => raiseH N H G (roof N H G b k)

theorem roof_mono (N H G b : ℕ) : Monotone (roof N H G b) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [roof,raiseH]
  omega

/-- A named resource unit, with value and peak proved together. -/
def Done (_m : Scheme N w H G) (g : Gauge K) (b : ℕ) (x : W K)
    (p : Code W (Mat I J)) (A : Matrix I J K) (k : ℕ) : Prop :=
  Expr g p x A (k*w) (roof N H G b k)

def times [Address I] [Address J] [Address S] (m : Scheme N w H G) (p : Code W (Mat I J)) (q : Code W (Mat J S)) :=
  Code.call m.mm p q

def pinv [Address I] [Address J] (m : Scheme N w H G) (p : Code W (Mat I J)) :=
  (p.seq m.solve).seq .snd

def plus (p q : Code W (Mat I J)) := Code.call Cache.plusM p q
def minus (p q : Code W (Mat I J)) := Code.call .minusM p q

variable {m : Scheme N w H G} {p : Code W (Mat I J)} {A : Matrix I J K}

omit [Fintype I] [Fintype J] in
theorem Done.start (m : Scheme N w H G) (h : Reads g p x A 0 0) (ha : Small g b A) :
    m.Done g b x p A 0 :=
  ⟨h.weaken (Nat.zero_le _) (Nat.zero_le _),ha⟩

omit [Fintype I] [Fintype J] in
theorem Done.atMost (hp : m.Done g b x p A j) (h : j ≤ k) : m.Done g b x p A k :=
  Expr.weaken hp (Nat.mul_le_mul_right _ h) (roof_mono _ _ _ _ h)

omit [Fintype I] [Fintype J] in
theorem Done.expr (hp : m.Done g b x p A j) : Expr g p x A (j*w) (roof N H G b j) := hp

theorem Done.mul [Address I] [Address J] [Address S] {q : Code W (Mat J S)} {B : Matrix J S K}
    (hp : m.Done g b x p A j) (hq : m.Done g b x q B k)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hs : Fintype.card S ≤ N) :
    m.Done g b x (m.times p q) (A*B) (j+k+1) := by
  have hv := hp.expr.mul hq.expr (m.product hi hs hj) hi hj hs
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
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) :
    ∃ k Q, m.Done g b x (m.pinv p) Q (j+1) ∧ Elim.Pivot A k Q := by
  obtain ⟨k,Q,hr,hq⟩ := m.elim hi hj K g _ A hp.expr.2
  have hs : Meets ((Code.snd : Code (Elim.Answer I J) _).run (height g) (k,Q)) Q 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨k,Q,⟨(Code.seq_meets (Code.seq_meets hp.expr.1 hr) hs).weaken ?_ ?_,
    (hq.small hp.expr.2 hi).mono ?_⟩,hq⟩
  · rw [Nat.succ_mul,Nat.add_zero]
  · rw [roof,raiseH]; omega
  · rw [roof,raiseH]; omega

end Scheme
end Rank2.Large
