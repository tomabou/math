import Rank2.OnlineExtension.Pool

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

namespace Pool
variable [Fact p.Prime] [DecidableEq K]

/-- A tail-recursive pass over an explicitly indexed array. Here the
body maps one ordinal to one of the three input matrices and a pair
of row and column ordinals, by a fixed list of divisions by lengths.
The 64 steps include projection, read, loop and book-keeping. -/
def sweep (f : Fin n → K) (i : ℕ) (hi : i ≤ n) (s : Run (Pool K p d)) :
    Run (Pool K p d) :=
  match i with
  | 0 => ⟨s.val,s.work+8,s.peak⟩
  | i+1 =>
    let t := s.val.insert (f ⟨i,hi⟩)
    sweep f i (by omega) ⟨t.val,s.work+t.work+64,max s.peak t.peak⟩
termination_by structural i

theorem sweep_ok (hp : p < d) (f : Fin n → K) (i : ℕ) (hi : i ≤ n)
    (s : Run (Pool K p d)) :
    Post (sweep f i hi s) (s.work+i*(128*limit d^2+64)+8) s.peak
      (fun t => Grows s.val t ∧ ∀ j : Fin n, j.val < i → t.Known (f j)) := by
  induction i generalizing s with
  | zero =>
    rw [sweep]
    exact ⟨⟨s.val.refl,fun _ h => (Nat.not_lt_zero _ h).elim⟩,by simp,le_rfl⟩
  | succ i ih =>
    rw [sweep]
    let t := s.val.insert (f ⟨i,hi⟩)
    let y : Run (Pool K p d) := ⟨t.val,s.work+t.work+64,max s.peak t.peak⟩
    have ht := insert_ok hp s.val (f ⟨i,hi⟩)
    have hy := ih (by omega) y
    refine ⟨⟨ht.val.1.trans hy.val.1, fun j hj => ?_⟩,hy.work.trans ?_,hy.peak.trans ?_⟩
    · by_cases h : j.val < i
      · exact hy.val.2 j h
      have : j = ⟨i,hi⟩ := Fin.ext (by dsimp;omega)
      rw [this]
      exact hy.val.1.known ht.val.2
    · have hw : t.work ≤ 128*limit d^2 := ht.work
      dsimp only [y]
      rw [Nat.succ_mul i]
      omega
    · exact max_le le_rfl (ht.peak.trans (Nat.zero_le _))

def area (m : ℕ) := 3*(m*2*(m*2))

def address (m : ℕ) : Fin (area m) ≃ Fin 3 × Line m × Line m :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (finProdFinEquiv.symm.trans (finProdFinEquiv.symm.prodCongr finProdFinEquiv.symm)))

def entry (B : Buf m K) (i : Fin 3 × Line m × Line m) : K :=
  let A := if i.1.val = 0 then B.1 else if i.1.val = 1 then B.2.1 else B.2.2
  A i.2.1 i.2.2

def seen (s : Pool K p d) (B : Buf m K) : Prop :=
  s.Known 1 ∧ (∀ i j, s.Known (B.1 i j)) ∧
    (∀ i j, s.Known (B.2.1 i j)) ∧ ∀ i j, s.Known (B.2.2 i j)

omit [Fact p.Prime] [DecidableEq K] in
theorem Grows.seen {s t : Pool K p d} {B : Buf m K} (h : Grows s t) (hs : s.seen B) :
    t.seen B :=
  ⟨h.known hs.1,fun i j => h.known (hs.2.1 i j),
    fun i j => h.known (hs.2.2.1 i j),fun i j => h.known (hs.2.2.2 i j)⟩

def gather (p d : ℕ) [Fact p.Prime] (B : Buf m K) : Run (Pool K p d) :=
  sweep (fun i => entry B (address m i)) (area m) le_rfl
    ((empty K p d).insert 1)

theorem gather_ok (hp : p < d) (B : Buf m K) :
    Post (gather p d B) (256*(area m+1)*limit d^2) 0 (fun s => s.seen B) := by
  have ha := insert_ok hp (empty K p d) 1
  have ht := sweep_ok hp (fun i => entry B (address m i)) (area m) le_rfl
    ((empty K p d).insert 1)
  have h : ∀ i, (gather p d B).val.Known (entry B i) := by
    intro i
    have hi := ht.val.2 ((address m).symm i) (Fin.isLt _)
    rw [Equiv.apply_symm_apply] at hi
    exact hi
  refine ⟨⟨ht.val.1.known ha.val.2,fun i j => h (0,i,j),fun i j => h (1,i,j),
    fun i j => h (2,i,j)⟩,ht.work.trans ?_,ht.peak.trans ha.peak⟩
  have hc : 1 ≤ limit d^2 := by change 0 < _;unfold limit;positivity
  have hw := ha.work
  have hm := Nat.mul_le_mul_left (area m) hc
  ring_nf at hm ⊢
  omega

end Pool

end Rank2.OnlineExtension.Span
