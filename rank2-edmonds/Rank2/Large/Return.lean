import Rank2.Large.Retry
import Rank2.Large.Raised

/-! Unwinding the level recursion. If the tail asks for a witness on
the present level, all tests at this level have already succeeded.
Otherwise the tail's answer can be propagated verbatim. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels

variable {d m a b h k s l n w H G c v f q : ℕ} {I J K O T B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype T] [Online.Address T]
  [DecidableEq I] [DecidableEq J]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {P Z Z' : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K} {A : Matrix Unit (Line m) K}
  {u : LevelKernels d m a s T}
  {C : Batches m B k} {F : Labels B m} {Y : B → Finset J}
  {V W : Submodule K (Line m → K)} {o : Answer m}

def Solved (p : Zones (Fin m)) (L : Matrix O (Line m) K)
    (C : Matrix (Line m) (Line m) K) (R : Matrix (Line m) J K)
    (Z : Matrix (Line m) (Line m) K) (V : Submodule K (Line m → K))
    (A : Matrix Unit (Line m) K) (o : Answer m) :=
  (o = .pass ∧ Rows L V) ∨ Backed p L C R Z A o

def resume (k' : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (C : Batches m B k) (p : Zones (Fin m)) (F : Labels B m) (Y : B → Finset J)
    (O : Type) [Fintype O] [Online.Address O] (o : Answer m) :
    Flow (α.Replay d O) (LineRow m) (Answer m) :=
  match o with
  | .seeking i t => retry k' u α C p i t F Y O
  | _ => .exec .snd o

omit [Online.Address T] in
theorem resume_ok (k' : Scheme n w H G) (hs : Reach.Structure) (hz : Stage.Alphabet g b z)
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Available C n p x F Y P Z g v)
    (hc : ∀ j, Credit p x.center e.rhs Z L V j) (he : ann Z' = V) (hl : Rows L V)
    (h₁ : Solved p L x.center e.rhs Z' W A o) (h₂ : Priced g q c A o) :
    ∃ B' o', Solved p L x.center e.rhs Z (V ⊓ W) B' o' ∧
      Priced g (q+1) (c + rowStep u n H G b h) B' o' ∧
      Flow.Holds (resume k' u α C p F Y O o) (height g) (x.job L z P,A) B' o'
        (retryWork u w f) (retryPeak u n H G b h c) := by
  have ha : Reads g (Code.snd : Code (α.Replay d O) _) (x.job L z P,A) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  cases o with
  | pass =>
    have ht : Rows L W := (h₁.resolve_right (fun h => h)).2
    exact ⟨A,.pass,Or.inl ⟨rfl,le_inf hl ht⟩,trivial,
      Flow.Holds.weaken (Flow.exec_spec ha (Answer.pass (m := m))) (Nat.zero_le _) (Nat.zero_le _)⟩
  | found t =>
    have ht : Backed p L x.center e.rhs Z A (.found t) :=
      h₁.resolve_left (fun h => by cases h.1)
    exact ⟨A,.found t,Or.inr ht,Nat.le_succ_of_le h₂,
      Flow.Holds.weaken (Flow.exec_spec ha (Answer.found t)) (Nat.zero_le _) (Nat.zero_le _)⟩
  | seeking i t =>
    have hh := h₁.resolve_left (fun h => by cases h.1)
    have hi := hh.2 Z (by rw [he]; exact hc)
    obtain ⟨B',o',hs',hp,hr⟩ := retry_ok k' hs hz hf hb hi h₂.2 h₂.1
    exact ⟨B',o',Or.inr hs',hp,hr⟩

def width (u : LevelKernels d m a s T) (n H G b h q : ℕ) :=
  vol (m*2+1) h + q * rowStep u n H G b h

omit [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [DecidableEq K] [DecidableEq I] [DecidableEq J] [Online.Address T] in
theorem width_next (u : LevelKernels d m a s T) (n H G b h q : ℕ) :
    width u n H G b h (q+1) = width u n H G b h q + rowStep u n H G b h := by
  unfold width
  rw [Nat.succ_mul,Nat.add_assoc]

def wall (u : LevelKernels d m a s T) (n H G b h v q : ℕ) :=
  2 + blockPeak u b h v n H G + retryPeak u n H G b h (width u n H G b h q)

omit [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [DecidableEq K] [DecidableEq I] [DecidableEq J] [Online.Address T] in
theorem wall_mono (u : LevelKernels d m a s T) (n H G b h v q : ℕ) :
    wall u n H G b h v q ≤ wall u n H G b h v (q+1) := by
  unfold wall retryPeak
  rw [width_next]
  exact Nat.add_le_add_left (Nat.add_le_add_left (step_mono u (Nat.le_add_right ..)) _) _

end Rank2.Large.Site
