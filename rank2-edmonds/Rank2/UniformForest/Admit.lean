import Rank2.UniformForest.KeepSurvey

/-! Admit each subtree by its stored cardinality. No sorting of the
logical node set occurs in the implementation. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

open Run

variable {x : A K}



open scoped Classical

theorem admitted (h : K → ℕ) (x : A K) (Y : Memory m p) (k : ℕ) (i : Y.nodes) :
    Reads h (QueueTarget.admit Y k i) (x,GroupWrite.size Y)
      (decide (i ∈ Ballot.targets Y k)) := by
  cases he : Y.forest.selected i <;>
    simp [Reads,QueueTarget.admit,Code.atIdx,Code.run,
      Run.bind,Run.pure,Run.step,GroupWrite.size,Ballot.target,Inner.size,he]

theorem target (h : K → ℕ) (x : A K) (Y : Memory m p) (k : ℕ) :
    Neutral h (QueueTarget.run Y k) x (Ballot.targets Y k) := by
  have he := keep List.toFinset (sizes h x Y)
    (filter Finset.univ.toList (admitted h x Y k))
  rw [show (Finset.univ.toList.filter
    (fun i => decide (i ∈ Ballot.targets Y k))).toFinset = Ballot.targets Y k from by
      ext i;simp] at he
  exact he

@[macro_inline] def approved (a : Layout Y) (k : ℕ) (i : Fin m) :=
  allTrue (a.physical.read i).selected (decide (a.grouped.count i ≤ k)) true

theorem approved_at (a : Layout Y) (k : ℕ) (i : Y.nodes) :
    approved a k (atRoot Y i) = true ↔ i ∈ Ballot.targets Y k := by

  let o : Ref Y := Ref.point (atRoot Y i) i rfl
  have he : o.idx = i := Ref.idx_point ..
  have hh : a.grouped.count (atRoot Y i) = count (Y.forest.set i) :=
    (a.fits o).card.trans (congrArg (fun j => count (Y.forest.set j)) he)
  simp [approved,allTrue,a.valid.selected,hh,Ballot.target,Inner.size]

@[macro_inline] def flags (a : Layout Y) (k : ℕ) : Flags Y (Ballot.targets Y k) :=
  ⟨approved a k, approved_at a k⟩

@[macro_inline] def runTargets (a : Layout Y) (k c : ℕ) (A : Wire) :
    Marks (QueueTarget.run (A:=A) Y k) (fun _ : Flags Y (Ballot.targets Y k) => Ballot.targets Y k)
      c (80*m+9) where
  run _ _ :=
    let z := fill fun i => Run.step (approved a k i) 48
    ⟨⟨z.val.get,by
      intro i
      rw [show z.val.get _ = approved a k (atRoot Y i) from Measure.value _ _]
      exact approved_at a k i⟩,z.work,z.peak⟩
  ok := by
    intro K _ _ N h x y hx
    have hv := fill_ok (f:=fun i => Run.step (approved a k i) 48)
      (w:=48) (b:=0) (P:=fun i a => True) (fun _ => ⟨trivial,le_rfl,le_rfl⟩)
    obtain ⟨w,hw⟩ := target h x Y k
    refine ⟨w,?_,?_⟩
    · simpa only [Nat.eq_zero_of_le_zero hv.peak] using hw
    · have := rate_large (N+w)
      exact (hv.work.trans (show fillW m 48 ≤ c*w+(80*m+9) from by
        unfold fillW;omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  same _ _ _ := ⟨rfl,rfl⟩

end Queue
end Rank2.UniformForest
