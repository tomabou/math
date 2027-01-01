import GeneralMatching.Alarm.Ticket

/-! 更新対象の根だけ予約を入れ直す。同じ時刻の同点解はどれでもよい。 -/
namespace GM.Alarm
open Finset WM Search Owner GM.Priority
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T : Nodes}
variable {f f' : Priority.Values} {q m q' m' : Diary} {x : Notice} {b : Sheet} {t : Atlas}
  {r : ℕ → ℕ} {o : Option Notice} {l : List ℕ} {c : Bid}
variable {h h' : Cards} {r' : ℕ → ℕ} {tags : Tags}

def replace (n : ℕ) (tags : Tags) (h : Cards) (b : Sheet) (m : Diary) (i : ℕ) :=
  put n m i (quote n tags h b i)
def refresh (n : ℕ) (tags : Tags) (h : Cards) (b : Sheet) (m : Diary) (l : List ℕ) :=
  l.foldl (replace n tags h b) m

theorem refresh_built (h0 : Built n m) : Built n (refresh n tags h b m l) := by
  induction l generalizing m with
  | nil => exact h0
  | cons i l ih => exact ih (h0.put ..)

theorem refreshed (hi : i < 2^n) (sm : ∀ j ∈ l, j < 2^n) :
    Trie.get n (refresh n tags h b m l) i =
      if i ∈ l then quote n tags h b i else Trie.get n m i := by
  induction l generalizing m with
  | nil => simp [refresh]
  | cons j l ih =>
    change Trie.get n (refresh n tags h b (replace n tags h b m j) l) i = _
    rw [ih (fun _ h => sm _ (List.mem_cons_of_mem _ h)),replace]
    by_cases e : i = j
    · subst j; simp
    simp [e,put_other (sm _ List.mem_cons_self) hi e]

theorem Exact.congr (u : Exact n F s y τ g f m i)
    (eq : ∀ x, Request F s y τ g f i x ↔ Request H s' y' τ g' f' i x) :
    Exact n H s' y' τ g' f' m i :=
  ⟨fun hx => (eq _).mp (u.mem hx),fun hx => u.min ((eq _).mpr hx)⟩

namespace Prepared
variable (p : Prepared n F s y τ g r t tags h) (data : Sync n F.leaves (pin n t) f b)
include p data

theorem refresh_ok (h0 : Built n m) (sm : ∀ i ∈ l, i < 2^n)
    (rest : ∀ i < 2^n, i ∉ l → Exact n F s y τ g f m i) :
    Booked n F s y τ g f (refresh n tags h b m l) := by
  refine ⟨refresh_built h0,?_⟩
  intro i hi
  rw [Exact,refreshed hi sm]
  split
  · exact p.correct data hi
  exact rest i hi (by assumption)

theorem start (cat : Catalog F.R id l) :
    Booked n F s y τ g f (refresh n tags h b .empty l) := by
  apply p.refresh_ok data (Priority.empty _)
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := cat.mem.mp hi
    exact p.sm _ (F.roots hj)
  · intro i _ no
    refine ⟨fun val => by rw [Trie.get_empty] at val; contradiction,?_⟩
    intro x hx
    exact (no (cat.get hx.root)).elim

theorem update (o : Booked n F s y τ g f m) (hv : v ∈ F.leaves) (c : Bid) :
    Booked n F s y τ g (Priority.reduce f v c)
      (replace n tags h (Priority.revise n t b v c) m (F.top v)) := by
  have next := data.revise p.stamp p.sm hv c
  have hi := p.sm _ (F.roots (Tree.index (F.leaves_sub hv)))
  apply p.refresh_ok next (l:=[F.top v]) o.built
  · simpa using hi
  intro i key no
  have ne : i ≠ F.top v := by simpa using no
  have unchanged (u) (eq : F.top u = i) : Priority.reduce f v c u = f u := by
    rw [Priority.reduce,Priority.assign,if_neg (by rintro rfl; exact ne eq.symm)]
  apply (o.root _ key).congr
  intro x
  constructor
  · intro wt; cases wt with
    | openAt a b c => exact .openAt a b c
    | reach a b hu e val => exact .reach a b hu e ((unchanged _ e).trans val)
  intro wt; cases wt with
  | openAt a b c => exact .openAt a b c
  | reach a b hu e val => exact .reach a b hu e ((unchanged _ e).symm.trans val)

end Prepared
end
end GM.Alarm

