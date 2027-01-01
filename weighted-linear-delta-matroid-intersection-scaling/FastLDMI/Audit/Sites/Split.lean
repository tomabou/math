import FastLDMI.Audit.Sites.Clean

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
variable [DecidableEq K] {D : Finset V} {l : List V} {P : List (Site V K)}
    {L R : List (Label V K)}

inductive SplitRows (h : V → V) (B : Matrix V V K) (k : ℕ) (l : List V) (D : Finset V) :
    List (Label V K) → ℕ → Prop
  | run {P n} : FreshRows h B k l P n →
    SplitRows h B k l D (clean B l D P).result (n+(clean B l D P).time)

theorem split_pad (a : l = order d s) (z : Seed.Split d h B k s D P m) :
    ∃ L, SplitRows h B k l D L m ∧ project L = P ∧ Named d L := by
  cases z with
  | run w =>
    obtain ⟨Q,r,rfl,t⟩ := (fresh_iff a).mp w
    obtain ⟨p,q,u⟩ := clean_exact (B:=B) (D:=D) a t
    rw [← u]
    exact ⟨_,.run r,q,p⟩

theorem SplitRows.exact (z : SplitRows h B k l D L m) (a : l = order d s) :
    Seed.Split d h B k s D (project L) m ∧ Named d L := by
  cases z with
  | run v =>
    obtain ⟨w,t⟩ := v.exact a
    obtain ⟨p,q,u⟩ := clean_exact (B:=B) (D:=D) a t
    rw [q,u]
    exact ⟨.run w,p⟩

theorem SplitRows.unique (z : SplitRows h B k l D L m) (w : SplitRows h B k l D R n)
    (v : Ready d l) : L = R ∧ m = n := by
  cases z with
  | run q =>
    cases w with
    | run p =>
      obtain ⟨rfl,rfl⟩ := q.unique p v
      exact ⟨rfl,rfl⟩

end FastLDMI.Audit.Sites
