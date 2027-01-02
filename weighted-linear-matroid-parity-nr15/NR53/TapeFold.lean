import NR53.Tape

/-! Traversing an index list. The representation uses a dynamic length
and one indirect read per iteration. -/
set_option autoImplicit false
namespace NR53.Tape
open Finset
variable {V : Type} {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}

variable {Y X : Type}

def fold (f : Y → ℕ → Y) (z : Y) (a : Ids) :=
  scan z (fun i v => f v (a.2 i)) a.1

theorem first (f : Y → ℕ → Y) (z : Y) (a : Ids) {i j : ℕ} (h : i ≤ a.1) :
    scan z (fun k v => f v (store a.2 a.1 j k)) i =
      scan z (fun k v => f v (a.2 k)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scan,scan,ih (by omega),store_other _ _ (show i ≠ a.1 by omega)]

theorem fold_push (f : Y → ℕ → Y) (z : Y) (a : Ids) (i : ℕ) :
    fold f z (push a i) = f (fold f z a) i := by
  unfold fold push
  dsimp only
  rw [scan,store_same,first _ _ _ le_rfl]

theorem paid_fold {a : I → X} {ids : I → Ids} {z : I → Y} {f : I → Y → ℕ → Y}
    {U : I → ℝ} (h : Budget T) (g : Budget U)
    (src : Paid F a ids T) (beginning : Paid F a z T)
    (limit : ∀ i, ((ids i).1:ℝ)*U i ≤ T i)
    (step : Paid F (fun j : I × Y × ℕ => (a j.1,j.2.1,j.2.2))
      (fun j => f j.1 j.2.1 j.2.2) (fun j => U j.1)) :
    Paid F a (fun i => fold (f i) (z i) (ids i)) T := by
  let s := fun i => scan (z i) (fun k v => f i v ((ids i).2 k))
  apply (Paid.input.pair src).seq
  apply Paid.loop (s := s) (n := fun i => (ids i).1) h g 1 (by simpa using limit)
    Paid.input.snd.fst (Paid.input.fst.seq beginning)
  let J := Tick (fun i => (ids i).1)
  have p := Paid.input (F := F) (T := fun j : J => U j.1)
    (a := fun j : J => (((a j.1,ids j.1),j.2.val),s j.1 j.2.val))
  have cell := (p.fst.fst.snd.snd.pair p.fst.snd).thenFixed
    (Fixed.left.get Fixed.right) (fun j => g j.1)
  exact (p.fst.fst.fst.pair (p.snd.pair cell)).seq (step.pull
    (fun j : J => (j.1,s j.1 j.2.val,(ids j.1).2 j.2.val)))

end NR53.Tape
