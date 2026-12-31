import Rank2.Stack

/-! Combining all costs of compression. -/
set_option autoImplicit false
noncomputable section
namespace Rank2
open Elim MM Run

namespace Elim

def GaussTable (t : ℕ → ℕ) (G : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (I J : Type) [Fintype I] [Fintype J],
    Fintype.card I ≤ n → Fintype.card J ≤ n →
    ∃ p : Solve I J, Gauss p (t n) (4*n) (G*(4*n))

theorem gauss_table {s : ℝ} (hs : SpeedElim s) :
    ∃ (G : ℕ) (D : ℝ) (t : ℕ → ℕ), 0 < D ∧ GaussTable t G ∧
      ∀ n : ℕ, (t n : ℝ) ≤ D * (n:ℝ)^s := by
  obtain ⟨G,D,hd,h⟩ := hs
  refine ⟨G,D,fun n => ⌊D*(n:ℝ)^s⌋₊,hd,?_,fun n => Nat.floor_le (by positivity)⟩
  intro n hn I J _ _ hi hj
  obtain ⟨p,w,hp,hw⟩ := h n hn I J hi hj
  refine ⟨p,?_⟩
  intro K _ _ g b A ha
  obtain ⟨r,P,hr,hP⟩ := hp K g b A ha
  exact ⟨r,P,hr.weaken (Nat.le_floor hw) le_rfl,hP⟩

end Elim
namespace Compress

theorem ready {t w : ℕ → ℕ} {C G N : ℕ}
    (hw : SquareTable w C) (ht : GaussTable t G)
    (hn : 0 < N) {I J T : Type} [Fintype I] [Fintype J] [Fintype T]
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hl : Fintype.card T ≤ N) :
    ∃ k : Parts I J T, Ready k N (w N) (t N) (C*N) (G*(4*N)) := by
  obtain ⟨a,ha⟩ := ht N hn _ _ hi hj
  obtain ⟨l,hL⟩ := ht N hn _ _ hi hl
  obtain ⟨v,hv⟩ := ht N hn _ _ hl hj
  obtain ⟨pu,hpu⟩ := hw N hn _ _ _ hj hl hi
  obtain ⟨apu,hapu⟩ := hw N hn _ _ _ hi hl hj
  obtain ⟨vp,hvp⟩ := hw N hn _ _ _ hl hi hj
  obtain ⟨vpa,hvpa⟩ := hw N hn _ _ _ hl hj hi
  obtain ⟨ql,hql⟩ := hw N hn _ _ _ hl hl hi
  obtain ⟨rw,hrw⟩ := hw N hn _ _ _ hl hl hj
  exact ⟨⟨a,l,v,pu,apu,vp,vpa,ql,rw⟩,hn,hi,hj,hl,ha,hL,hv,hpu,hapu,hvp,hvpa,hql,hrw⟩

end Compress
open Compress
namespace Pencil
variable {n p m : ℕ}

abbrev Pre (n p m : ℕ) := Code (Data n p m) (Both Index (Buf m))

def Prepared (q : Pre n p m) (w C G : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (a : Data n p m K), InputBound g b a →
    ∃ B : Basic m K,
      let N := 2*extent n p m
      let h := prepareH N (C*N) (G*(4*N)) b
      Meets (q.run (height g) a) ((base a).rank,B.buf) w h ∧
      B.Small g h ∧ Universal (base a) (u a) (v a) (base a).rank B


theorem prepared {t w : ℕ → ℕ} {C G : ℕ}
    (hw : SquareTable w C) (ht : GaussTable t G) (n p m : ℕ) :
    let N := 2*extent n p m
    ∃ q : Pre n p m, Prepared q (26*(N*N) + prepareW N (w N) (t N)) C G := by
  let N := 2*extent n p m
  have hn : 0 < N := by unfold N extent; omega
  have hi : n ≤ N := by unfold N extent; omega
  have hj : p ≤ N := by unfold N extent; omega
  have hl : m*2 ≤ N := by unfold N extent; omega
  obtain ⟨k,hk⟩ := ready hw ht hn (I := Fin n) (J := Fin p) (T := Line m)
    (by simpa using hi) (by simpa using hj) (by simpa using hl)
  refine ⟨stack.seq (prepare k),?_⟩
  intro K _ _ g b a ha
  obtain ⟨B,hr,hB,hA⟩ := prepare_correct hk K g b _ _ _ ha.1 ha.2.1 ha.2.2
  exact ⟨B,(Code.seq_meets (stack_meets g a hn hi hj hl) hr).weaken le_rfl
    (by rw [Nat.zero_max]),hB,hA⟩

def PreSpeed (s : ℝ) : Prop :=
  ∃ (C G : ℕ) (D : ℝ), 0 < D ∧ ∀ n p m : ℕ, ∃ (q : Pre n p m) (w : ℕ),
    Prepared q w C G ∧ (w:ℝ) ≤ D * (extent n p m : ℝ)^s

theorem pre_speed {s : ℝ} (hs : 2 < s) (hm : Speed 1 1 1 s) : PreSpeed s := by
  obtain ⟨C,w,hw,hw'⟩ := table hm
  obtain ⟨G,D,t,hd,ht,ht'⟩ := gauss_table (speed_of_square hs hm)
  refine ⟨C,G,(78 + 8*D + 12*C)*(2:ℝ)^s,by positivity,?_⟩
  intro n p m
  obtain ⟨q,hq⟩ := prepared hw ht n p m
  refine ⟨q,_,hq,?_⟩
  let N := 2*extent n p m
  have hn : 0 < N := by unfold N extent; omega
  have he : ((2:ℝ)*extent n p m)^s = (2:ℝ)^s * (extent n p m : ℝ)^s :=
    Real.mul_rpow (by norm_num) (by positivity)
  have hpow : (N:ℝ)^s = (2:ℝ)^s * (extent n p m : ℝ)^s := by
    unfold N
    push_cast
    exact he
  change ((26*(N*N) + prepareW N (w N) (t N) : ℕ) : ℝ) ≤ _
  unfold prepareW
  rw [mul_assoc (78 + _ + _) _ _, ← hpow]
  push_cast
  linarith [hw' N,ht' N,square_le hn hs.le]

end Pencil
end Rank2
