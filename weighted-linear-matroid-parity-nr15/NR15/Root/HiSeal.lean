import NR53.ReduceCorrect
import NR53.PeelSlip

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Wedge.Spin NR53.Wedge.Spin.Fold NR53.Branched NR53.Branched.Reduce
variable {F : Type} [Field F] {n k l : ℕ}
  {i : Fin n} {f g : Replace.Packet F}
  {s t u : Slip F (Fin n)} {xs ys zs : List (Slip F (Fin n))}

def cooked (xs : List (Slip F (Fin n))) := broad (Fold.fold xs)

theorem first (s : Slip F (Fin n)) (xs) :
    ∃ t ys, Fold.fold (s::xs) = t :: ys ∧ Joins s t := by
  rw [Fold.fold]
  cases Fold.fold xs with
  | nil => exact ⟨s,[],rfl,rfl,rfl⟩
  | cons t ys =>
    rw [Fold.insert]
    split
    next h => exact ⟨_,_,rfl,h⟩
    exact ⟨_,_,rfl,rfl,rfl⟩

def apart (s : Slip F (Fin n)) (xs : List (Slip F (Fin n))) :=
  ∀ t ys, xs = t::ys → ¬ Joins s t

def separate (xs : List (Slip F (Fin n))) (s : Slip F (Fin n)) :=
  ∀ t ys, xs = ys ++ [t] → ¬ Joins t s

theorem divide (h : apart s xs) : Fold.fold (s::xs) = s :: Fold.fold xs := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    obtain ⟨u,ys,e,q⟩ := first t xs
    rw [Fold.fold,e,Fold.insert,ite_eq_right]
    exact fun g => h _ _ rfl ⟨g.1.trans q.1.symm,g.2.trans q.2.symm⟩

theorem unclosed (h : apart s ys) (w : separate xs s) :
    ∃ zs, Fold.fold (xs ++ s::ys) = zs ++ s :: Fold.fold ys ∧
      (zs = [] → xs = []) := by
  induction xs with
  | nil => exact ⟨[],divide h,fun _ => rfl⟩
  | cons a xs ih =>
    have w' : separate xs s := by
      intro t k e
      exact w t (a::k) (by rw [e];rfl)
    obtain ⟨zs,p,q⟩ := ih w'
    rw [List.cons_append,Fold.fold,p]
    cases zs with
    | nil =>
      rw [List.nil_append,Fold.insert,ite_eq_right (w a [] (by rw [q rfl]; rfl))]
      exact ⟨[a],rfl,by simp⟩
    | cons b zs =>
      rw [List.cons_append,Fold.insert]
      split
      · exact ⟨joined a b::zs,rfl,by simp⟩
      exact ⟨a::b::zs,rfl,by simp⟩

theorem sealed_row (h : apart s ys) (w : separate xs s) (b : ¬ Tiny s.domain) :
    ∃ zs, cooked (xs ++ s::ys) = zs ++ s::cooked ys := by
  obtain ⟨zs,p,_⟩ := unclosed h w
  exact ⟨broad zs,by simp [cooked,p,broad,tiny,b]⟩

def qty (i : Fin n) (xs : List (Slip F (Fin n))) :=
  (xs.filter (fun s => decide (i ∈ s.domain))).length

theorem qty_in (e : i ∈ s.domain) : qty i (s::xs) = qty i xs + 1 := by
  simp [qty,e]
theorem qty_out (e : i ∉ s.domain) : qty i (s::xs) = qty i xs := by
  simp [qty,e]

theorem qty_insert (s : Slip F (Fin n)) (xs) (i : Fin n) :
    qty i (broad (Fold.insert s xs)) ≤ qty i (broad xs) + if i ∈ s.domain then 1 else 0 := by
  cases xs with
  | nil =>
    simp only [Fold.insert]
    by_cases h : Tiny s.domain <;> by_cases m : i ∈ s.domain <;> simp [broad,tiny,h,m,qty]
  | cons t xs =>
    rw [Fold.insert]
    split
    · by_cases h : Tiny t.domain <;> by_cases m : i ∈ t.domain <;> simp [broad,tiny,joined,qty,h,m]
    by_cases h : Tiny s.domain <;> by_cases m : i ∈ s.domain <;> simp [broad,tiny,h,m,qty]

theorem qty_le (i : Fin n) (xs : List (Slip F (Fin n))) :
    qty i (cooked xs) ≤ qty i xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    refine (qty_insert a (Fold.fold xs) i).trans ?_
    by_cases m : i ∈ a.domain
    · rw [qty_in m,ite_eq_left m]
      exact Nat.add_le_add_right ih _
    rw [qty_out m,ite_eq_right m]
    exact ih

end Logbook
end NR15.Root.High
