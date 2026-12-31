import Rank2.Forest.Path
import Rank2.Rules

/-!
# Programs for the doubling table and path search

All index operations are explicit. Construction of the ℓ levels takes
O(mℓ²) operations, since each level can be built independently. One search
observes at most ℓ rows. All queries are supplied as programs in the same
syntax, and their costs and heights are included in the bound.
-/
set_option autoImplicit false
noncomputable section

namespace Rank2.Forest
open Code Run

variable {A B : Wire} {K I : Type} [Field K] [DecidableEq K]
    {m l w W H G : ℕ} {h : K → ℕ}

theorem read_meets {p : Code A (Table I B)} {q : Code A (Addr I)} {x : A K}
    {v : I → B K} {i : I} (hp : Meets (p.run h x) v w H) (hq : Meets (q.run h x) i W G) :
    Meets ((p.read q).run h x) (v i) (w + (W + 1)) (max H G) := by
  rw [run]
  simp only [Meets,bind_val,bind_work,bind_peak,step,hp.1,hq.1,true_and,Nat.max_zero]
  exact ⟨Nat.add_le_add hp.2.1 (Nat.add_le_add_right hq.2.1 _),max_le_max hp.2.2 hq.2.2⟩

namespace PathCode

abbrev Vertex (m : ℕ) := Addr (Fin m)
abbrev Parent (m : ℕ) := Table (Fin m) (Vertex m)
abbrev Levels (m l : ℕ) := Table (Fin l) (Parent m)

def square (m : ℕ) : Code (Parent m) (Parent m) :=
  .tab fun i => .read .arg (.atIdx .arg i)

theorem square_meets (p : Fin m → Fin m) :
    Meets ((square m).run h p) (fun i => p (p i)) (m*5) 0 := by
  unfold square
  simpa only [Fintype.card_fin] using (Code.tab_meets (h := h) (x := p)
    (v := fun i => p (p i)) (p := fun i => Code.read .arg (.atIdx .arg i))
    (w := 3) (b := 0) (fun i => by simp [run,atIdx,Meets,Run.pure,step]))

def power (m : ℕ) : ℕ → Code (Parent m) (Parent m)
  | 0 => .arg
  | n+1 => .seq (power m n) (square m)

variable {s : Support m} (T : Tree s)

theorem power_meets (n : ℕ) :
    Meets ((power m n).run h T.parent) (T.jump n) (n*(m*5)) 0 := by
  induction n with
  | zero =>
    change Meets (Code.arg.run (A := Parent m) h T.parent) T.parent (0*(m*5)) 0
    simp [Meets,run,Run.pure]
  | succ n ih =>
    rw [power,Nat.succ_mul]
    exact seq_meets ih (square_meets _)

def jumps (m l : ℕ) : Code (Parent m) (Levels m l) :=
  .tab fun n => power m n.val

theorem jumps_meets (l : ℕ) :
    Meets ((jumps m l).run h T.parent) (fun n => T.jump n.val) (l*(l*(m*5)+2)) 0 := by
  have hh := Code.tab_meets (p := fun n : Fin l => power m n.val) (h := h)
    (v := fun n => T.jump n.val) (x := T.parent) (w := l*(m*5)) (b := 0)
    fun n => (power_meets T n.val).weaken (Nat.mul_le_mul_right _ n.isLt.le) le_rfl
  rw [Fintype.card_fin] at hh
  exact hh

abbrev Search (A : Wire) (m l : ℕ) := Both (Both A (Levels m l)) (Vertex m)
abbrev Test (A : Wire) (m : ℕ) := Code (Both A (Vertex m)) Flag

def middle (A : Wire) (m : ℕ) (k : Fin l) : Code (Search A m l) (Vertex m) :=
  .read ((Code.fst.seq .snd).atIdx k) .snd

def choose (p : Test A m) (k : Fin l) : Code (Search A m l) (Vertex m) :=
  .keep (middle A m k)
    (.cond ((Code.pair (.seq .fst (.seq .fst .fst)) .snd).seq p) (.seq .fst .snd) .snd)

def seek (p : Test A m) : (n : ℕ) → n ≤ l → Code (Search A m l) (Vertex m)
  | 0,_ => .snd
  | n+1,hn => .seq (.pair .fst (choose p ⟨n,hn⟩)) (seek p n (Nat.le_of_succ_le hn))

def state (T : Tree s) (x : A K) (l : ℕ) (i : Fin m) : Search A m l K :=
  ((x,fun n => T.jump n.val),i)

variable {p : Test A m} {P : Fin m → Prop} [DecidablePred P] {x : A K}

theorem choose_meets (k : Fin l) (i : Fin m)
    (hp : ∀ j, Meets (p.run h (x,j)) (decide (P j)) w H) :
    Meets ((choose p k).run h (state T x l i))
      (if P (T.jump k.val i) then i else T.jump k.val i) (w+4) H := by
  obtain ⟨hv,hw,hh⟩ := hp (T.jump k.val i)
  by_cases he : P (T.jump k.val i) <;>
    simp [choose,middle,state,atIdx,run,Meets,Run.pure,step,hv,he] <;> omega

theorem seek_meets (i : Fin m) (n : ℕ) (hn : n ≤ l)
    (hp : ∀ j, Meets (p.run h (x,j)) (decide (P j)) w H) :
    Meets ((seek p n hn).run h (state T x l i)) (T.locate P n i) (n*(w+4)) H := by
  induction n generalizing i with
  | zero => simp [seek,state,Tree.locate,run,Run.pure,Meets]
  | succ n ih =>
    let j := if P (T.jump n i) then i else T.jump n i
    have hfst : Meets ((Code.fst (A := Both A (Levels m l)) (B := Vertex m)).run h
        (state T x l i)) (state T x l i).1 0 0 := by simp [run,Run.pure,Meets]
    have hnext := pair_meets hfst (choose_meets T ⟨n,hn⟩ i hp)
    have he : T.locate P (n+1) i = T.locate P n j := by
      unfold j
      rw [Tree.locate]
      split <;> rfl
    rw [seek,he,Nat.succ_mul,Nat.add_comm]
    simpa only [Nat.zero_add,Nat.zero_max,max_self] using
      seq_meets hnext (ih j (Nat.le_of_succ_le hn))

end PathCode
end Rank2.Forest
