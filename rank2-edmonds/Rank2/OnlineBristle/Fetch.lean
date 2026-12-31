import Rank2.OnlineBristle.Strip
import Rank2.OnlineBundle.Evaluator

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineBristle
open Online Online.Ordinal
open Forest Forest.Space UniformForest UniformForest.Queue Internal Code
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t : ℕ} {Y : Memory m p} {q : Meso.Delay.Handler m n p a}
    {R : Vector (Thin.Choice (Line m)) m} {r : Bristle.Index Y}
open scoped Classical

theorem hit (v : Layout Y) {i : Fin m} (hi : admit v k i = true) :
    ∃ j, i = atRoot Y j ∧ OnlineShelf.locate Y (Ballot.targets Y k) i.val = some j := by
  have hr : i ∈ Set.range (atRoot Y) := by
    by_contra hn
    exact Bool.false_ne_true ((idle v k i hn).symm.trans hi)
  obtain ⟨j,hj⟩ := hr
  subst i
  exact ⟨j,rfl,OnlineShelf.live _ ((at_root v k j).mp hi)⟩

theorem miss (v : Layout Y) (i : ℕ)
    (hi : ∀ h : i < m, ¬admit v k ⟨i,h⟩ = true) :
    OnlineShelf.locate Y (Ballot.targets Y k) i = none := by
  cases h : OnlineShelf.locate Y (Ballot.targets Y k) i with
  | none => rfl
  | some j =>
    obtain ⟨hj,he⟩ := OnlineShelf.located.mp h
    subst i
    exact False.elim (hi (atRoot Y j).isLt ((at_root v k j).mpr hj))

@[macro_inline] def blank (q : Meso.Delay.Handler m n p a)
    (r : Bristle.Index Y) (hc : 8 ≤ c) :
    EC (OnlineShelf.fetch q r none) c (t+8) := by
  rw [OnlineShelf.fetch]
  refine (EC.tab (a:=2) (fun i => EC.tab (a:=0) (fun j =>
      EC.lit false (by omega)) ?_) ?_).mono le_rfl ?_
  all_goals
    simp only [show Listing.fee (Fin 0) = 1 from rfl]
    omega

@[macro_inline] def fetchEC (d : OnlineDelay.Access q c t) (v : Layout Y)
    (R : Vector (Thin.Choice (Line m)) m) (k : ℕ) (hc : 8 ≤ c) (i : ℕ) :
    EC (OnlineShelf.fetch q (indices Y R) (OnlineShelf.locate Y (Ballot.targets Y k) i))
      c (t+8) := by
  if h : i < m then
    if ha : admit v k ⟨i,h⟩ then
      let z := Ref.point ⟨i,h⟩ (hit v ha).choose (hit v ha).choose_spec.1
      have he : OnlineShelf.locate Y (Ballot.targets Y k) i = some z.idx := by
        rw [show z.idx = (hit v ha).choose from Ref.idx_point ..]
        exact (hit v ha).choose_spec.2
      rw [he]
      exact (strip d v R z).mono le_rfl (by omega)
    else
      rw [miss v i (k:=k) (fun _ => ha)]
      exact blank q _ hc
  else
    rw [miss v i (k:=k) (fun hu => False.elim (h hu))]
    exact blank q _ hc

end Rank2.OnlineBristle

