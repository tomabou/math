import Rank2.OnlineExtension.Format
import Rank2.UniformDense.Fill

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- A copy into the balanced online representation. Scalar values are
read only, and every constructor and address traversal is charged. -/
structure Loaded (N : ℕ) (A : Wire) (x : A K) (y : Run (Storage A K)) (w : ℕ) : Prop where
  rep : Rep N A y.val x
  spent : y.work ≤ w*rate N
  peak : y.peak = 0

namespace Loaded
variable {N : ℕ} {A B : Wire} {x : A K} {y : B K}
    {s : Run (Storage A K)} {t : Run (Storage B K)}

theorem pair (h : Loaded N A x s a) (k : Loaded N B y t b) :
    Loaded N (Both A B) (x,y) (join s t) (a+b+1) := by
  refine ⟨h.rep.pair k.rep,?_,by simp [join,h.peak,k.peak]⟩
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.add_le_add h.spent k.spent)
    (le_trans (by decide) (rate_large N))

theorem scalar (x : K) : Loaded N Scalar x (Run.step x 16) 1 :=
  ⟨rfl,by rw [Nat.one_mul];exact (show 16 ≤ 16384 by decide).trans (rate_large _),rfl⟩

theorem collect {I : Type} [Fintype I] [Address I] [Listing I]
    {x : I → A K} {s : I → Run (Storage A K)} (h : ∀ i, Loaded N A (x i) (s i) w)
    (hi : Fintype.card I ≤ N) :
    Loaded N (Table I A) x (Listing.collect s)
      (Fintype.card I*w+(Listing.fee I+1)*(Fintype.card I+1)) := by
  refine ⟨⟨(Listing.depth s).trans (limit_mono hi),fun i => ?_⟩,?_,?_⟩
  · rw [Listing.read]
    exact (h i).rep
  · apply (Listing.collect_work s).trans
    rw [Nat.add_mul _ _ (rate N),Nat.mul_assoc]
    exact Nat.add_le_add (by
      simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).spent))
      (listCost_rate hi)
  rw [Listing.collect_peak]
  simp only [(h _).peak]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le (fun _ _ => le_rfl))

end Loaded

def alphabet (z : Vector K d) : Run (Storage (Point d) K) :=
  Listing.collect fun i => Run.step (z.get i) 16

def block (M : Matrix (Line m) (Line m) K) : Run (Storage (Mat (Line m) (Line m)) K) :=
  Listing.collect fun i => Listing.collect fun j => Run.step (M i j) 16

def volume (d m : ℕ) := d+side m+side m+m
def region (m : ℕ) := m*2*(m*2+4*(m*2+1))+4*(m*2+1)
def space (d m : ℕ) := (d+2*(d+1)) + (region m + (region m + region m + 1) + 1) + 1

def encode (z : Vector K d) (B : Buf m K) : Run (Storage (Request d m) K) :=
  join (alphabet z) (join (block B.1) (join (block B.2.1) (block B.2.2)))

theorem alphabet_ok (m : ℕ) (z : Vector K d) :
    Loaded (volume d m) (Point d) z.get (alphabet z) (d+2*(d+1)) := by
  have h := Loaded.collect (N:=volume d m) (I:=Fin d) (A:=Scalar) (K:=K)
    (x:=z.get) (s:=fun i => Run.step (z.get i) 16)
    (fun i => Loaded.scalar _) (by simp [volume]; omega)
  rw [Fintype.card_fin,Nat.mul_one] at h
  exact h

theorem block_ok (d : ℕ) (M : Matrix (Line m) (Line m) K) :
    Loaded (volume d m) (Mat (Line m) (Line m)) M (block M) (region m) := by
  have hi : Fintype.card (Line m) ≤ volume d m := by rw [line_size];unfold volume side;omega
  have h := Loaded.collect (K:=K) (A:=Table (Line m) Scalar) (I:=Line m) (x:=fun i => M i)
    (s:=fun i => Listing.collect fun j => Run.step (M i j) 16)
    (fun i => Loaded.collect (K:=K) (I:=Line m) (A:=Scalar) (x:=M i) (s:=fun j => Run.step (M i j) 16)
      (fun j => Loaded.scalar _) hi) hi
  rw [line_size,Nat.mul_one] at h
  exact h

theorem encode_ok (z : Vector K d) (B : Buf m K) :
    Loaded (volume d m) (Request d m) (z.get,B) (encode z B) (space d m) :=
  (alphabet_ok m z).pair ((block_ok d B.1).pair ((block_ok d B.2.1).pair (block_ok d B.2.2)))

end Rank2.OnlineExtension
