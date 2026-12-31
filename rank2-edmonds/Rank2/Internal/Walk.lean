import Rank2.Internal.Rate

/-! Reconstructing just three path products costs linear time.
Padding each path at the root avoids any depth computation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Rate
open Surface Transfer Pencil Frag
open Forest (Tree)

abbrev Path (m : ℕ) := Both (Parents m) (Both (Rates m) (SiteIndex m))

variable {m h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {T : Tree (Support.all m)} {r i : Fin m} {x : K} {g : Gauge K}
    {p : Fin m → Fin m} {V : Rates m K}

def accum (p : Fin m → Fin m) (V : Rates m K) : ℕ → Fin m → K
  | 0,_ => 1
  | n+1,i => accum p V n (p i) * (V i).2

def walk (m : ℕ) : ℕ → Code (Path m) Scalar
  | 0 => .lit true
  | n+1 =>
    let I := (Code.snd.seq .snd : Code (Path m) (SiteIndex m))
    let D := (Code.snd.seq .fst : Code (Path m) (Rates m))
    .mul (.seq (.pair .fst (.pair D (.read .fst I))) (walk m n))
      (.seq (.read D I) .snd)

def walkW (n : ℕ) := 3*n+1
def walkH (n h : ℕ) := (n+1)*(h+3)

theorem walk_ok (hV : Low g h (Rates m) V) (p : Fin m → Fin m) (n : ℕ) (i : Fin m) :
    Cost g (walk m n) (p,V,i) (accum p V n i) (walkW n) (walkH n h) := by
  induction n generalizing i with
  | zero =>
    exact (Cost.lit (A := Path m) g (p,V,i) true).weaken le_rfl (by simp [walkH])
  | succ n ih =>
    have hp := (Peek.fst (A := Parents m) (B := Both (Rates m) (SiteIndex m))
      g p (V,i)).cost (h := 0) (fun _ => trivial)
    have ht := Peek.snd (A := Parents m) (B := Both (Rates m) (SiteIndex m)) g p (V,i)
    have hi := ht.right.cost (h := 0) trivial
    have hd := ht.left.cost hV
    have hl := (hp.pair (hd.pair (hp.read hi))).seq (ih (p i))
    have hr := (hd.read hi).right
    apply (hl.mul hr).weaken
    · unfold walkW; omega
    · unfold walkH
      rw [Nat.succ_mul (n+1)]
      have hh := Nat.le_mul_of_pos_left (h+3) (by omega : 0 < n+1)
      omega

theorem accum_eq (T : Tree (Support.all m)) (M : Surface m K) (r i : Fin m) (x : K)
    {n : ℕ} (hn : T.depth i ≤ n) :
    accum T.parent (gather T.parent M r x) n i =
      T.weight (M.update r x).mid (M.update r x).rhs i := by
  induction n generalizing i with
  | zero =>
    have hi : i = T.root := by
      by_contra h
      have := T.up i rfl h
      omega
    rw [hi,accum,T.weight_root]
  | succ n ih =>
    rw [accum,value_eq]
    by_cases hi : i = T.root
    · rw [hi,ite_eq_left rfl,mul_one,T.rooted,ih _ (by rw [T.base]; omega)]
    · rw [ite_eq_right hi,T.weight_step _ _ (show Support.all m i = true from rfl) hi,
        ih _ (by rw [T.up i rfl hi] at hn; omega)]

theorem weight_ok {M : Surface m K}
    (hV : Low g h (Rates m) (gather T.parent M r x)) (i : Fin m) :
    Cost g (walk m m) (T.parent,gather T.parent M r x,i)
      (T.weight (M.update r x).mid (M.update r x).rhs i) (walkW m) (walkH m h) := by
  have hh := walk_ok hV T.parent m i
  rw [accum_eq _ _ _ _ _ (T.depth_lt_size (i := i) rfl).le] at hh
  exact hh

end Rank2.Internal.Bridge.Rate
