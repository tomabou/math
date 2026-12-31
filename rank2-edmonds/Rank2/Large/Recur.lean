import Rank2.Large.Through

/-! Full forward search and, at its first failure, the backward
traversal through the successful preceding levels. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels Layers Bank

variable {d m a b h k s l n w H G v f q : ℕ} {I J K O T B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B] [Fintype T] [Online.Address T]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {P Z : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K}
  {u : LevelKernels d m a s T} {C : Batches m B k} {F : Labels B m} {Y : B → Finset J}
  {V : Submodule K (Line m → K)} {i : Fin m} {j : O}

def rest (k' : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (C : Batches m B k) (p : Zones (Fin m)) (F : Labels B m) (Y : B → Finset J)
    (O : Type) [Fintype O] [Online.Address O] (a : MasksAt B m q)
    (next : Labels B m → α.Passage d s B T O q) (y : BatchStatus B m O) :
    α.Passage d s B T O (q+1) :=
  match y.2 with
  | some (i,j) =>
    ((seed k' u α C p F Y i j).right _).map fun o => (.cons y.1 a,o)
  | none =>
    (through (next y.1)).bind fun r =>
      ((resume k' u α C p F Y O r.2).right _).map fun o => (.cons y.1 r.1,o)

def recur (k' : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (C : Batches m B k) (p : Zones (Fin m)) (Y : B → Finset J) (O : Type) [Fintype O] [Online.Address O] :
    {q : ℕ} → MasksAt B m q → Labels B m → α.Passage d s B T O q
  | _,.nil,_ => .exec (.pair .fst (blank m)) (.nil,.pass)
  | _,.cons t a,F =>
    (front _ (runAll k' u α C p F Y O t)).bind
      (rest k' u α C p F Y O a (recur k' u α C p Y O a))

def perLevel (u : LevelKernels d m a s T) (w k f t : ℕ) :=
  t*blockCost u w k f t + seedWork m + retryWork u w f

def spent (u : LevelKernels d m a s T) (w k f : ℕ) (S : B → Finset T)
    (y y' : Layers B T K m s q) :=
  (q+1)*perLevel u w k f (Fintype.card B) + Layers.tally u.N u.t a S S y y'

omit [DecidableEq I] [Online.Address T] in
theorem recur_nil (k' : Scheme n w H G) (u : LevelKernels d m a s T) (α : Site m I J)
    (C : Batches m B k) (p : Zones (Fin m)) (Y : B → Finset J)
    (O : Type) [Fintype O] [Online.Address O] (F : Labels B m) (S : B → Finset T)
    (g : Gauge K) (y : α.Job d O K) (b h v f : ℕ) :
    Flow.Holds (recur k' u α C p Y O .nil F) (height g)
      (tape (B := B) (T := T) (K := K) (m := m) (s := s) .nil,y)
      (tape (B := B) (T := T) (K := K) (m := m) (s := s) .nil,
        (0 : Matrix Unit (Line m) K)) (.nil,.pass)
      (spent (K := K) u w k f S .nil .nil) (wall u n H G b h v 0) := by
  let t := tape (B := B) (T := T) (K := K) (m := m) (s := s) .nil
  have h₁ : Meets ((Code.fst : Code (α.Gate d s B T O 0) _).run (height g) (t,y)) t 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ := blank_ok g m (W := α.Gate d s B T O 0) (t,y)
  rw [recur]
  exact Flow.Holds.weaken (Flow.exec_spec (pair_meets h₁ h₂) _)
    (by simp only [spent,perLevel]; omega) (by unfold wall; omega)

end Rank2.Large.Site
