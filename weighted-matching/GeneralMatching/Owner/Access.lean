import GeneralMatching.Owner.Path

/-! n 回たどれば根の代表に着く。各回は高さ n の表を一度読む。 -/
namespace GM.Owner
open Finset Search
noncomputable section

open WM

abbrev Atlas := Trie.T Mark
def pin (n : ℕ) (t : Atlas) (i : ℕ) := Trie.lookup n t i (0,none)
def jump (n : ℕ) (t : Atlas) (i : ℕ) := (pin n t i).2.getD i
def climb (n : ℕ) (t : Atlas) (i : ℕ) := (jump n t)^[n] i
def owner (n : ℕ) (t : Atlas) (i : ℕ) := (pin n t (climb n t i)).1
def side (n : ℕ) (t : Atlas) (a b i : ℕ) := owner n t a + owner n t b - i

def Stamped (n : ℕ) (F : Tree) (r : ℕ → ℕ) (t : Atlas) := Index F r (pin n t)

variable {F H : Tree} {G : Network} {K : Cycles} {z a b i j k v w e x u n m : ℕ}
  {r : ℕ → ℕ} {p : ℕ → Mark} {S T : Nodes}

variable {t : Atlas}

theorem Stamped.climb_aux (h : Stamped n F r t) (v : ℕ) (hv : v ∈ F.leaves) (m : ℕ)
    (bound : F.I.card ≤ 2^m * mass F (pin n t) v) :
    (jump n t)^[m] v = r (F.top v) := by
  change Index F r (pin n t) at h
  induction m generalizing v with
  | zero =>
    cases eq : link (pin n t) v with
    | none => exact (h.last hv eq).2.symm
    | some w => exact (Nat.not_lt_zero _ (h.follow hv bound eq).1).elim
  | succ m ih =>
    rw [Function.iterate_succ_apply,jump]
    change (jump n t)^[m] ((link (pin n t) v).getD v) = _
    cases eq : link (pin n t) v with
    | none =>
      rw [show (none : Option ℕ).getD v = v from rfl]
      have same : jump n t v = v := by change (link (pin n t) v).getD v = _; rw [eq]; rfl
      exact (Function.iterate_fixed same m).trans (h.last hv eq).2.symm
    | some w =>
      have a := h.next hv eq
      exact (ih _ a.above (h.follow hv bound eq).2).trans (congrArg r a.top)

theorem Stamped.climb (h : Stamped n F r t) (sm : Peel.Short n F.I) (hv : v ∈ F.leaves) :
    Owner.climb n t v = r (F.top v) :=
  h.climb_aux v hv n (Index.limit h hv sm.card)

theorem Stamped.owner (h : Stamped n F r t) (sm : Peel.Short n F.I) (hv : v ∈ F.leaves) :
    Owner.owner n t v = F.top v := by
  rw [Owner.owner,h.climb sm hv,Index.root h _ (Tree.index (F.leaves_sub hv))]

namespace P
open WM.Machine WM.Machine.Code

def pin : Code ℝ (fun x : ℕ × Atlas × ℕ => Owner.pin x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary ((atom .zeroI).pair (atom .none)) .getD

def jump : Code ℝ (fun x : (ℕ × Atlas × ℕ) × ℕ => Owner.jump x.1.1 x.1.2.1 x.2) :=
  ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq pin).snd.binary arg.snd .getD

def climb : Code ℝ (fun x : ℕ × Atlas × ℕ => Owner.climb x.1 x.2.1 x.2.2) :=
  times arg.fst arg.snd.snd jump

def owner : Code ℝ (fun x : ℕ × Atlas × ℕ => Owner.owner x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair climb)).seq pin).fst

def side : Code ℝ (fun x : ℕ × Atlas × ℕ × ℕ × ℕ =>
    Owner.side x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let a := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq owner
  let b := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd.fst)).seq owner
  (a.binary b .plusI).binary arg.snd.snd.snd.snd .minusI

theorem pin_time (n : ℕ) (t : Atlas) (i : ℕ) :
    pin.time (n,t,i) ≤ 151*n+55 := by
  have := Trie.P.get_time (W:=ℝ) n i t
  unfold pin; scalar_time; omega

theorem climb_time (n : ℕ) (t : Atlas) (i : ℕ) :
    climb.time (n,t,i) ≤ (151*n+100)*n+30 := by
  unfold climb
  apply le_trans (times_le _ _ _ _ (151*n+93) ?_)
  · scalar_time; rw [show 7+(151*n+93) = 151*n+100 by omega]; omega
  · intro j; have := pin_time n t j; unfold jump; scalar_time; omega

theorem owner_time (n : ℕ) (t : Atlas) (i : ℕ) :
    owner.time (n,t,i) ≤ 175*(n+1)^2 := by
  have := pin_time n t (Owner.climb n t i)
  have := climb_time n t i
  unfold owner; scalar_time; ring_nf at *; omega

theorem side_time (n : ℕ) (t : Atlas) (a b i : ℕ) :
    side.time (n,t,a,b,i) ≤ 410*(n+1)^2 := by
  have := owner_time n t a
  have := owner_time n t b
  unfold side; scalar_time; have : 1 ≤ (n+1)^2 := Nat.pow_pos (Nat.succ_pos n)
  omega

end P
end
end GM.Owner

