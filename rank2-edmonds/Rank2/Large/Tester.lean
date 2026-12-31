import Rank2.Large.Order
import Rank2.Large.Shrink
import Rank2.Assembly.Compose

/-! The compact test routine first extracts actual independent
columns and then calls the certified local procedure on their
restriction. The alphabet is a shared input handle. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Finset Module Run Code Polynomial

structure Tester (d M r : ℕ) (P : ℕ[X]) where
  build : ∀ (m : ℕ) (T : Type) [Fintype T] [Online.Address T], Reach.Build d m T
  valid : ∀ (m : ℕ) (T : Type) [Fintype T] [Online.Address T], m ≤ M → Fintype.card T ≤ m*2 →
    Reach.Finds (build m T) (r*(width m)^6) P

theorem testers (h : Reach.Speed) :
    ∃ l r P, ∀ d M, l*(width M)^2 ≤ d → Nonempty (Tester d M r P) := by
  obtain ⟨l,r,P,h⟩ := h
  refine ⟨l,r,P,?_⟩
  intro d M hd
  classical
  let choose : ∀ (m : ℕ) (T : Type) [Fintype T] [Online.Address T], Reach.Build d m T :=
    fun m T _ _ =>
      if h₁ : l*(width m)^2 ≤ d ∧ Fintype.card T ≤ 4*width m then
        (h d m h₁.1 T h₁.2).choose
      else .pair (matrix fun _ _ => .lit false) (.tab fun _ => .tab fun _ => .lit false)
  refine ⟨@choose,?_⟩
  intro m T _ _ hm ht
  have h₁ : l*(width m)^2 ≤ d := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_left hm 1) _)).trans hd
  have h₂ : Fintype.card T ≤ 4*width m := by unfold width; omega
  simp only [choose,dite_eq_left (show l*(width m)^2 ≤ d ∧ Fintype.card T ≤ 4*width m from ⟨h₁,h₂⟩)]
  exact (h d m h₁ T h₂).choose_spec

namespace Tester

variable {d M r m b h n N : ℕ} {P : ℕ[X]} {T K : Type} [Fintype T] [Online.Address T] [DecidableEq T]
  [Field K] [DecidableEq K] {g : Gauge K} {z : Fin d → K}
  {A : Matrix (Line m) T K} {C : Matrix (Line m) (Line m) K}

abbrev Input (d m : ℕ) (T : Type) :=
  Both (Point d) (Both (Mat (Line m) (Line m)) (Mat (Line m) T))

abbrev Sample (m : ℕ) := Both (Mat (Line m) (Line m)) (Table (Line m) (Point m))

def find (q : Tester d M r P) : Flow (Input d m T) (Sample m) (Finset T) :=
  (Dense.shrink.runOn (.seq .snd .snd)).bind fun D =>
    .exec (.seq (.pair .fst (.pair (.seq .snd .fst)
      (.seq (.seq .snd .snd) (getRows id ((↑) : D → T))))) (q.build m D)) D

def cost (r n N : ℕ) := Dense.shrinkCost n N + matCost n n 4 + r*(width n)^6

def peak (P : ℕ[X]) (d b h n N : ℕ) := Dense.peak N h + P.eval (b+h+d+n)

structure Result (g : Gauge K) (b : ℕ) (C : Matrix (Line m) (Line m) K)
    (A : Matrix (Line m) T K) (D : Finset T) (Y : Matrix (Line m) (Line m) K)
    (x : Line m → Fin m → K) : Prop where
  span : (pick A D).mulVecLin.range = A.mulVecLin.range
  card : Fintype.card D ≤ m*2
  small : Small g b Y
  bounded : ∀ i, Stage.Bounded g b (x i)
  test : Reach.TestMatrix C A Y
  samples : Reach.Samples C (pick A D) Y x

omit [DecidableEq T] [DecidableEq K] [Online.Address T] in
theorem of_basis {D : Finset T} {Y : Matrix (Line m) (Line m) K}
    (ht : Reach.TestMatrix C (pick A D) Y) (he : (pick A D).mulVecLin.range = A.mulVecLin.range) :
    Reach.TestMatrix C A Y := by
  obtain ⟨B,hB⟩ := range_factor he.le
  obtain ⟨F,hF⟩ := range_factor he.ge
  intro I L
  rw [ht,← passive_all,← passive_all]
  constructor
  · intro hr; rw [hF]; exact hr.right F
  · intro hr; rw [hB]; exact hr.right B

theorem find_ok (q : Tester d M r P) (hz : Stage.Alphabet g b z)
    (hm : m ≤ M) (hc : Small g h C) (ha : Small g h A)
    (hk : m*2 ≤ n) (hn : n ≤ N) (ht : Fintype.card T ≤ N) :
    ∃ D Y x, Result g (peak P d b h n N) C A D Y x ∧
      Flow.Holds q.find (height g) (z,C,A) (Y,x) D (cost r n N) (peak P d b h n N) := by
  have hi := (line_size m).le.trans hk
  obtain ⟨D,hD,he,hr⟩ := Dense.shrink_ok ha hi ht hn
  rw [line_size] at hD
  have hq : Reads g (Code.seq .snd .snd : Code (Input d m T) _) (z,C,A) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hp : Small g h (pick A D) := ha.submatrix _ _
  obtain ⟨Y,x,hw,hy,hx,htest,hs⟩ := q.valid m D hm hD K g b h z C (pick A D) hz hc hp
  have hf : Meets ((Code.fst : Code (Input d m T) _).run (height g) (z,C,A)) z 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : Reads g (Code.seq .snd .fst : Code (Input d m T) _) (z,C,A) C 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hv := rectangular_take g A id ((↑) : D → T)
  have hh := seq_meets (pair_meets hf (pair_meets hu (seq_meets hq hv))) hw
  have hmn : m ≤ n := by omega
  have hb : P.eval (b+h+d+m) ≤ peak P d b h n N :=
    (eval_mono P (Nat.add_le_add_left hmn _)).trans (Nat.le_add_left _ _)
  refine ⟨D,Y,x,⟨he,hD,hy.mono hb,fun i => (hx i).mono hb,of_basis htest he,hs⟩,
    Flow.Holds.weaken (Flow.Holds.bind (hr.runOn hq) (Flow.exec_spec hh _)) ?_ ?_⟩
  · have hv' := matCost_mono hi (hD.trans hk) (le_refl 4)
    have hw' := Nat.mul_le_mul_left r (Nat.pow_le_pow_left
      (show width m ≤ width n from Nat.add_le_add_left hmn _) 6)
    unfold cost; omega
  · unfold peak at *; omega

end Tester
end Rank2.Large
