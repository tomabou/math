import Rank2.Meso.Tools
import Rank2.Large.Order

/-! Avoid the full terminal-to-terminal product. Right multiplication by a selected inverse of R preserves zero testing on rows in its span. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer

namespace Strip

variable {d n p m s h w M N B G c t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
  {L : Matrix (Fin n) (Line s) K} {E : Matrix (Line m) (Line s) K}
  {R : Matrix (Line s) (Fin p) K} {T : Mid s K} {α : Fin s → K}
  {a : Tools m n p s}

open Large

omit [DecidableEq K] in
theorem compressed_iff {r : ℕ} {Q : Matrix (Fin p) (Line s) K}
    (hp : Elim.Pivot R r Q) (L : Matrix (Fin n) (Line s) K) :
    L * (R * Q) ≠ 0 ↔ L * R ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    have hh := congrArg (· * R) h
    rw [Matrix.mul_assoc,hp.exact,Matrix.zero_mul] at hh
    exact hh
  · intro h
    rw [←Matrix.mul_assoc,h,Matrix.zero_mul]

def flagCheck (n s : ℕ) : Code (Mat (Fin n) (Line s)) Flag :=
  anyAll fun i : Fin n × Line s => Tests.neg (.isZero (Code.get .arg i.1 i.2))

theorem flagCheck_ok (ha : Ready a M N w B G) (g : Gauge K)
    (L : Matrix (Fin n) (Line s) K) :
    Tests (flagCheck n s) (height g) L (L ≠ 0) (10*(M*N)) 0 := by
  have hæ : Reads g Code.arg L L 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hf := anyAll_spec (fun i : Fin n × Line s => (Tests.zero (get_meets i.1 i.2 hæ)).not)
  refine (hf.iff ?_).weaken ?_ le_rfl
  · constructor
    · rintro ⟨i,hi⟩ rfl
      exact hi rfl
    · intro hn
      by_contra! hm
      exact hn (Matrix.ext fun i j => hm (i,j))
  · rw [Fintype.card_prod]
    have ht := Nat.mul_le_mul ha.west ha.width
    have hp := Nat.mul_pos (ha.pos.trans_le ha.le) ha.pos
    omega

def compress (a : Tools m n p s) :
    Code (Input m n p s) (Mat (Line s) (Line s)) :=
  let R : Code (Input m n p s) (Mat (Line s) (Fin p)) := .seq .snd (.seq .snd .snd)
  Code.call a.right R ((R.seq a.row).seq .snd)

def rowHeight (M N B G h : ℕ) := prodH M B h (solveH (2*N) G h)

theorem compress_ok (ha : Ready a M N w B G) (hR : Small g h R)
    (α : Fin s → K) (L : Matrix (Fin n) (Line s) K) (E : Matrix (Line m) (Line s) K) :
    ∃ r Q, Elim.Pivot R r Q ∧
      Cost g (compress a) (α,L,E,R) (R*Q) (2*w) (rowHeight M N B G h) := by
  let r : Code (Input m n p s) (Mat (Line s) (Fin p)) := .seq .snd (.seq .snd .snd)
  have hr : Cost g r (α,L,E,R) R 0 h := ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hR⟩
  obtain ⟨k,Q,hq,_,hm⟩ := solve_expr hr.expr ha.row (ha.width.trans (by omega))
  have hi := ha.width.trans ha.le
  have hv : Cost g ((r.seq a.row).seq .snd) (α,L,E,R) Q (0+w) (solveH (2*N) G h) :=
    ⟨hm.1,hm.2⟩
  exact ⟨_,_,hq,(hr.matMul hv ha.right hi ha.east hi).weaken (by omega) le_rfl⟩

variable {v : Code (Input m n p s) (Mat (Fin n) (Line s))} {u : ℕ}

def hit (a : Tools m n p s) (p : Code (Input m n p s) (Mat (Fin n) (Line s))) :=
  (Code.call a.left p (compress a)).seq (flagCheck n s)

theorem hit_ok (ha : Ready a M N w B G) (hR : Small g h R)
    (hl : Cost g v (α,L,E,R) (L*T) t u) :
    Tests (hit a v) (height g) (α,L,E,R) (L*T*R ≠ 0) (t+3*w+10*(M*N))
      (prodH M B u (rowHeight M N B G h)) := by
  obtain ⟨_,Q,hq,hc⟩ := compress_ok ha hR α L E
  have hi := ha.width.trans ha.le
  have hm := hl.matMul hc ha.left ha.west hi hi
  obtain ⟨f,he,hf⟩ := flagCheck_ok ha g (L*T*(R*Q))
  exact ⟨f,he.trans (compressed_iff hq _),(seq_meets hm.run hf).weaken (by omega) (by omega)⟩

end Strip
end Rank2.Meso
