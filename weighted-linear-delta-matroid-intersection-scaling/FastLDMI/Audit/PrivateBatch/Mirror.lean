import FastLDMI.Audit.PrivateBatch.Replacement

/-! # Substituting at all occurrences in a displayed program -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Audit.PrivateBatch
open Global Numeric Numeric.Dynamic Subcalls
noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 3700
set_option synthInstance.maxSize 2500

variable {A B C O K : Type} [Field K] [DecidableEq K] {m i : ℕ}
    {p : Bank m i K} {op : Scaling.Task A B}


variable {b : Subcalls.Book p} {alt : Alternate O m i K} {δ : O → ℕ}
    {f : O → CellOrigin.Isolated.Trace C} {t : Boundary.Stream m i K}
    {l r : List Token} {j : List O}

inductive Mirror (b : Subcalls.Book p) (alt : Alternate O m i K) :
    Boundary.Stream m i K → List Token → List O → List Token → Prop
  | endList : Mirror b alt [] [] [] []
  | outer {t l i r} (x) (tail : Mirror b alt t l i r) :
      Mirror b alt (.basic x :: t) (.outer x :: l) i (.outer x :: r)
  | localRun {t l i r} (y) (tail : Mirror b alt t l i r) :
      Mirror b alt (.instruction y :: t) (inlineLine p y :: l) i (inlineLine p y :: r)
  | serve {t l i r j u c v} (call : Delivery b alt j u c v) (tail : Mirror b alt t l i r) :
      Mirror b alt (.service j :: t) (u.map token ++ l) (c ++ i) (v.map token ++ r)

theorem all_services (a : Upgrades b alt δ f) (d : Display b t l) :
    ∃ i r, Mirror b alt t l i r := by
  induction d with
  | nil => exact ⟨_,_,.endList⟩
  | cons x _ ih =>
    obtain ⟨i,r,u⟩ := ih
    cases x with
    | outer x => exact ⟨_,_,.outer x u⟩
    | localRun y => exact ⟨_,_,.localRun y u⟩
    | serve h =>
      obtain ⟨_,_,p⟩ := redirect a h
      exact ⟨_,_,.serve p u⟩

theorem mirror_cost (a : Upgrades b alt δ f) (d : Mirror b alt t l j r) :
    clock r + saved δ j = clock l ∧ r.filterMap Token.external = l.filterMap Token.external := by
  induction d with
  | endList => exact ⟨rfl,rfl⟩
  | outer x _ ih =>
    constructor
    · exact (Nat.add_assoc _ _ _).trans (congrArg (_ + ·) ih.1)
    · simp only [List.filterMap_cons,ih.2]
  | localRun y _ ih =>
    constructor
    · exact (Nat.add_assoc _ _ _).trans (congrArg (_ + ·) ih.1)
    · simp only [List.filterMap_cons,ih.2]
  | serve h _ ih =>
    have e := (delivered a h).2.2
    constructor
    · rw [clock_append,clock_append,clock_map,clock_map,saved_append]
      have := ih.1
      omega
    · rw [List.filterMap_append,List.filterMap_append,external_map,external_map,ih.2]

/-- Any requested worker occupies an interval of the transformed whole
program. The order and disjointness of intervals within a service are
encoded by Layout, and Mirror concatenates whole services. -/
theorem mirror_interval (a : Upgrades b alt δ f) (d : Mirror b alt t l j r)
    {z : O} (h : z ∈ j) :
    ∃ L R, r = L ++ ((f z).items.map item).map token ++ R := by
  induction d with
  | endList => cases h
  | outer x _ ih =>
    obtain ⟨L,R,e⟩ := ih h
    exact ⟨.outer x :: L,R,by rw [e];rfl⟩
  | localRun y _ ih =>
    obtain ⟨L,R,e⟩ := ih h
    exact ⟨inlineLine p y :: L,R,by rw [e];rfl⟩
  | @serve t l i r j u c v call tail ih =>
    rcases List.mem_append.mp h with here | later
    · obtain ⟨L,R,e⟩ := (delivered a call).2.1.interval here
      refine ⟨L.map token,R.map token ++ r,?_⟩
      rw [e]
      simp only [List.map_append,List.append_assoc]
    · obtain ⟨L,R,e⟩ := ih later
      exact ⟨v.map token ++ L,R,by rw [e];simp only [List.append_assoc]⟩

theorem mirror_covered (a : Upgrades b alt δ f) (d : Mirror b alt t l j r) :
    (j.map fun z => (f z).time).sum ≤ clock r := by
  induction d with
  | endList => exact le_rfl
  | outer _ _ ih => exact ih.trans (Nat.le_add_left _ _)
  | localRun _ _ ih => exact ih.trans (Nat.le_add_left _ _)
  | serve call _ ih =>
    rw [List.map_append,List.sum_append,clock_append,clock_map]
    exact Nat.add_le_add (delivered a call).2.1.covered ih


end
end FastLDMI.Audit.PrivateBatch
