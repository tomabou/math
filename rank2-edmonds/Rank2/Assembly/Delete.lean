import Rank2.Assembly.Peak
import Rank2.Priority.Delete

/-! The point returned by a successful deletion is the starting point for
the next trial. A failed deletion retains the old array, including its
original point. The bit-length budget depends on the number tried. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Assembly
open Matrix Run Pencil Compress

variable {K L : Type} [Field K] [Field L] {n p m d w v i j k b h C G : ℕ}
    {a : Data n p m K} {B : Basic m K} {s : Support m} {g : Gauge K}
open Recovery Polynomial
attribute [local irreducible] Pencil.rank

variable [DecidableEq K] {P H : ℕ[X]} {q : Pass d m} {f : Inspect m}
    {z : Fin d → K}

def Current (B : Basic m K) (z : Fin d → K) (g : Gauge K) (b h : ℕ) (P : ℕ[X])
    (l : List (Fin m)) (x : Round d m K) : Prop :=
  let a := instanceOf B
  let s := x.2.2.1
  x.1 = a ∧ x.2.1 = Pencil.rank a (Support.all m) ∧
  Pencil.rank a s = x.2.1 ∧ x.2.2.2.1 = z ∧
  Stage.Bounded g (h + l.length*increment P b d m) x.2.2.2.2 ∧
  numeric a s x.2.2.2.2 = Pencil.rank a s ∧
  s = l.reverse.foldl (Pencil.discard a x.2.1) (Support.all m)

def trialW (m w v : ℕ) := 4*m + (w + scoreW m v + 2)

theorem deletion (hq : Stage.Achieves q 2 0 w P) (hf : Inspects f v G)
    (hh : Envelopes P H) (hb : InputBound g b (instanceOf B)) (hz : Stage.Alphabet g b z)
    {l : List (Fin m)} (hl : l.length ≤ m) (i : Fin m) {x : Round d m K}
    (hx : Current B z g b h P l x) :
    ∃ y, Meets ((attempt (execute q f) i).run (height g) x) y
      (trialW m w v) (laterH P H m d G b h) ∧ Current B z g b h P (i::l) y := by
  rcases x with ⟨a,r,s,z₀,t⟩
  dsimp only [Current] at hx
  obtain ⟨ha,hr,hs,he,ht,hn,hp⟩ := hx
  subst a z₀
  let u := Support.drop s i
  let a := instanceOf B
  have hi : Stage.Close a u t 2 := by
    have h' := trial_gap a s t hn i
    exact h'.2.1.trans h'.2.2
  obtain ⟨t',hw,ht',hn'⟩ := execute_ok hq hf hb hz ht hi
  have hh' := hw.weaken le_rfl (later_le hh hl)
  let y : Carry d m K := (z,t)
  refine ⟨_,attempt_meets (Z := Carry d m) (a := a) r s i y (z,t') hh',?_⟩
  unfold Recovery.next
  split
  next hle =>
    have hru : Pencil.rank a u = r :=
      Nat.le_antisymm ((rank_mono a (Support.drop_le s i)).trans hs.le) hle
    refine ⟨rfl,hr,hru,rfl,?_,hn',?_⟩
    · exact ht'.mono (by rw [List.length_cons,Nat.succ_mul]; omega)
    · dsimp only
      rw [List.reverse_cons,List.foldl_append,← hp,List.foldl_cons,List.foldl_nil,
        Pencil.discard,ite_eq_left hle]
  next hlt =>
    refine ⟨rfl,hr,hs,rfl,ht.mono (by rw [List.length_cons,Nat.succ_mul]; omega),hn,?_⟩
    dsimp only
    rw [List.reverse_cons,List.foldl_append,← hp,List.foldl_cons,List.foldl_nil,
      Pencil.discard,ite_eq_right hlt]

theorem deletions (hq : Stage.Achieves q 2 0 w P) (hf : Inspects f v G)
    (hh : Envelopes P H) (hb : InputBound g b (instanceOf B)) (hz : Stage.Alphabet g b z)
    (todo : List (Fin m)) {l : List (Fin m)} (hl : l.length + todo.length ≤ m)
    {x : Round d m K} (hx : Current B z g b h P l x) :
    ∃ y, Meets ((Code.loop (attempt (execute q f)) todo).run (height g) x) y
      (todo.length*trialW m w v) (laterH P H m d G b h) ∧
        Current B z g b h P (todo.reverse ++ l) y := by
  induction todo generalizing x l with
  | nil =>
    refine ⟨x,?_,by simpa using hx⟩
    simp [Code.loop,Code.run,Meets,Run.pure]
  | cons i todo ih =>
    obtain ⟨y,hw,hy⟩ := deletion hq hf hh hb hz (l := l) (by omega) i hx
    obtain ⟨u,hw',hu⟩ := ih (by simp_all only [List.length_cons]; omega) hy
    refine ⟨u,?_,by simpa using hu⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact (Code.seq_meets hw hw').weaken le_rfl (max_le le_rfl le_rfl)

end Rank2.Assembly
