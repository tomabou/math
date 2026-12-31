import Rank2.UniformForest.BudgetRows
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
open Epoch
variable {f : Rates} {j : Design m n p} {X : Assets f d m p} {s : Lane m p}
    {r₀ : Registers A s d n} {M : Meso.Delay.Handler m n p s.delay}

open Queue UniformDense
open scoped Classical

open OnlineMeter
namespace Budget
variable {e : Departure s} {D : Swing e}

open Meter RowDirectory
variable {H : Draft.Shape e.flight.ledger}
    {I : Type} {x : A K} {h : K → ℕ}

open OnlineFeed
variable {J T : Type}

structure Source (b : Bank A I T) [Fintype I] [Address I] (c a : ℕ) where
  size : ℕ
  card : size = Fintype.card I
  cell : ∀ i j, EC (b (OnlineFeed.position card i) j) c a

namespace Source
variable [Address I] [Address J] [Fintype I] [Fintype J]
    {u : Bank A I T} {v : Bank A J T}

noncomputable abbrev row (q : Source u c a) : Stream I :=
  ⟨q.size,OnlineFeed.position q.card⟩

theorem sorted (q : Source u c a) : q.row.Sorted Address.key := by
  refine ⟨?_,onto q.card⟩
  intro i j hij
  exact List.pairwise_iff_get.mp (pairwise_ordered Finset.univ) _ _ hij

omit [Fintype I] [Fintype J] in
theorem sortedSum {s : Stream I} {t : Stream J}
    (hs : s.Sorted Address.key) (ht : t.Sorted Address.key) :
    (s.merge t).Sorted Address.key := by
  constructor
  · intro i j
    refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ i <;> clear i <;> intro i
    · refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ j <;> clear j <;> intro j hj
      · simp only [Stream.merge,Function.comp_apply,Fin.append_left,show Address.key (I:=I ⊕ J) =
          Sum.elim Address.key (fun j => Address.span I + Address.key j) from rfl,Sum.elim_inl]
        exact hs.strict hj
      · simp only [Stream.merge,Function.comp_apply,Fin.append_left,Fin.append_right,
          show Address.key (I:=I ⊕ J) =
          Sum.elim Address.key (fun j => Address.span I + Address.key j) from rfl,Sum.elim_inl,Sum.elim_inr]
        exact lt_of_lt_of_le (show Address.key (s.get i) < Address.span I from
          Online.Address.lt _) (Nat.le_add_right ..)
    · refine Fin.addCases (m:=s.size) (n:=t.size) ?_ ?_ j <;> clear j <;> intro j hj
      · change s.size+i.val < j.val at hj
        omega
      · simp only [Stream.merge,Function.comp_apply,Fin.append_right,show Address.key (I:=I ⊕ J) =
          Sum.elim Address.key (fun j => Address.span I + Address.key j) from rfl,Sum.elim_inr]
        exact Nat.add_lt_add_left (ht.strict (Nat.lt_of_add_lt_add_left hj)) _

  · rintro (i|j)
    · obtain ⟨a,rfl⟩ := hs.onto i
      exact ⟨a.castAdd t.size,by simp [Stream.merge]⟩
    · obtain ⟨a,rfl⟩ := ht.onto j
      exact ⟨a.natAdd s.size,by simp [Stream.merge]⟩


theorem mergeLeft (x : Source u c a) (y : Source v c a)
    (i : Fin x.size) (ht : x.size+y.size = Fintype.card (I ⊕ J)) :
    OnlineFeed.position ht (i.castAdd y.size) = (.inl (OnlineFeed.position x.card i)) := by
  refine (position (sortedSum x.sorted y.sorted) _).trans ?_
  simp [Stream.merge]

theorem mergeRight (x : Source u c a) (y : Source v c a)
    (i : Fin y.size) (ht : x.size+y.size = Fintype.card (I ⊕ J)) :
    OnlineFeed.position ht (i.natAdd x.size) = (.inr (OnlineFeed.position y.card i)) := by
  refine (position (sortedSum x.sorted y.sorted) _).trans ?_
  simp [Stream.merge]


@[noinline,nospecialize] def selectCell (x y : ℕ)
    (b : Guard (Bank A (Fin x) T)) (b' : Guard (Bank A (Fin y) T))
    (z : Guard (Bank A (Fin (x+y)) T))
    (u : ∀ i : Fin x, z.spec (i.castAdd y) = b.spec i)
    (v : ∀ i : Fin y, z.spec (i.natAdd x) = b'.spec i)
    (left : ∀ i j, EC (b.spec i j) c a) (right : ∀ i j, EC (b'.spec i j) c a)
    (i : Fin (x+y)) (j : T) : EC (z.spec i j) c a := by
  induction i using Fin.addCases with
  | left i =>
    rw [u]
    exact left i j
  | right i =>
    rw [v]
    exact right i j

@[macro_inline] def joinCell (x y : ℕ)
    (b : Bank A (Fin x) T) (b' : Bank A (Fin y) T)
    (z : Bank A (Fin (x+y)) T)
    (u : ∀ i : Fin x, z (i.castAdd y) = b i)
    (v : ∀ i : Fin y, z (i.natAdd x) = b' i)
    (left : ∀ i j, EC (b i j) c a) (right : ∀ i j, EC (b' i j) c a) :
    ∀ i j, EC (z i j) c a := by
  let bs := Guard.wrap b
  let bt := Guard.wrap b'
  let zr := Guard.wrap z
  have hb : bs.spec = b := Guard.spec_wrap _
  have ht : bt.spec = b' := Guard.spec_wrap _
  have hz : zr.spec = z := Guard.spec_wrap _
  refine Eq.mp (congrArg
    (fun t : Bank A (Fin (x+y)) T => ∀ i j, EC (t i j) c a) hz) ?_
  exact selectCell x y bs bt zr (by rw [hz,hb];exact u)
    (by rw [hz,ht];exact v) (by rw [hb];exact left) (by rw [ht];exact right)

@[macro_inline] def append (x : Source u c a) (y : Source v c a) :
    Source (Sum.elim u v) c a where
  size := x.size+y.size
  card := by rw [Fintype.card_sum,x.card,y.card]
  cell := by
    have h : x.size + y.size = Fintype.card (I ⊕ J) := by
      rw [Fintype.card_sum,x.card,y.card]
    exact joinCell x.size y.size
      (fun i => u (OnlineFeed.position x.card i))
      (fun i => v (OnlineFeed.position y.card i))
      (fun i => Sum.elim u v (OnlineFeed.position h i))
      (by intro i; rw [mergeLeft x y,Sum.elim_inl])
      (by intro i; rw [mergeRight x y,Sum.elim_inr]) x.cell y.cell

end Source
end Budget
end Rank2.UniformForest.Interior
