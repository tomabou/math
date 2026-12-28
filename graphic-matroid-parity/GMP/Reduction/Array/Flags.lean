import GMP.Reduction.Array.Marks
import GMP.Reduction.Array.Order

/-!
# A local rule for the least usable original label

After the stable ordering, the first occurrence in a run is exactly the
least original identifier in that key class. The zero position uses a
saturating predecessor and an explicit initial-position test.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def sameEdge (x y : Edge) : Run Bool :=
  Cost.bind (Cost.eq x.1 y.1) fun a =>
  Cost.bind (Cost.eq x.2 y.2) fun b => Cost.conj a b

def samePair (x y : Pair) : Run Bool :=
  Cost.bind (sameEdge x.1 y.1) fun a =>
  Cost.bind (sameEdge x.2 y.2) fun b => Cost.conj a b

def usable (p : Pair) : Run Bool :=
  Cost.bind (Cost.eq p.1.1 p.1.2) fun a =>
  Cost.bind (Cost.eq p.2.1 p.2.2) fun b =>
  Cost.bind (sameEdge p.1 p.2) fun parallel =>
  Cost.bind (Cost.disj a b) fun looped =>
  Cost.bind (Cost.disj looped parallel) fun bad =>
  Cost.neg bad

def lookup (data ids : Array ℕ) (i : ℕ) : Run Pair :=
  Cost.bind (Cost.read ids i 0) (readKey data)

def first (i : ℕ) (prev curr : Pair) : Run Bool :=
  Cost.bind (samePair prev curr) fun same =>
  Cost.bind (Cost.neg same) fun diff =>
  Cost.bind (Cost.eq i 0) fun initial =>
  Cost.disj initial diff

def survivor (data ids : Array ℕ) (i : ℕ) : Run Bool :=
  Cost.bind (lookup data ids i) fun curr =>
  Cost.bind (Cost.sub i 1) fun j =>
  Cost.bind (lookup data ids j) fun prev =>
  Cost.bind (first i prev curr) fun fresh =>
  Cost.bind (usable curr) fun ok =>
  Cost.conj ok fresh

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem sameEdge_eq (x y : Fin n × Fin n) :
    sameEdge (edgeIndex x) (edgeIndex y) = (decide (x = y),5) := by
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp only [sameEdge,Cost.bind,Cost.eq,Cost.conj,edgeIndex,Prod.ext_iff,Fin.ext_iff,
    Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem samePair_eq (x y : (Fin n × Fin n) × Fin n × Fin n) :
    samePair (pairIndex x) (pairIndex y) = (decide (x = y),13) := by
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp [samePair,Cost.bind,Cost.conj,pairIndex,sameEdge_eq,Prod.ext_iff]

theorem usable_eq (p : Fin m) :
    usable (pairIndex (G.key p)) = (decide (G.usable p),15) := by
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp only [usable,Cost.bind,pairIndex,sameEdge_eq,Cost.eq,Cost.disj,Cost.neg]
  simp [edgeIndex,Instance.usable,Fin.ext_iff,and_assoc]
  exact and_congr decide_eq_false_iff_not (and_congr decide_eq_false_iff_not Iff.rfl)

theorem first_eq (p q : Fin m) (i : ℕ) :
    first i (pairIndex (G.key p)) (pairIndex (G.key q)) =
      (decide (i = 0 ∨ G.key p ≠ G.key q),19) := by
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp [first,Cost.bind,samePair_eq,Cost.eq,Cost.neg,Cost.disj]

theorem load_map {ps : List (Fin m)} {ids : Array ℕ} (ids_eq : ids.toList = ps.map Fin.val)
    {i : ℕ} (hi : i < ps.length) :
    load ids i = ps[i].val := by
  rw [load,← Array.getElem?_toList,ids_eq,List.getElem?_map,List.getElem?_eq_getElem hi]
  rfl

theorem lookup_eq {ps : List (Fin m)} {ids : Array ℕ} (ids_eq : ids.toList = ps.map Fin.val)
    {i : ℕ} (hi : i < ps.length) :
    lookup (encode G).2 ids i = (pairIndex (G.key ps[i]),31) := by
  have h : Cost.read ids i 0 = (ps[i].val,1) := Prod.ext (load_map ids_eq hi) rfl
  simp only [lookup,h,Cost.bind,readKey_eq]

def Fresh {ps : List (Fin m)} {i : ℕ} (hi : i < ps.length) : Prop :=
  i = 0 ∨ G.key ps[i-1] ≠ G.key ps[i]

instance {ps : List (Fin m)} {i : ℕ} (hi : i < ps.length) : Decidable (Fresh G hi) := by
  unfold Fresh
  infer_instance

theorem survivor_eq {ps : List (Fin m)} {ids : Array ℕ} (ids_eq : ids.toList = ps.map Fin.val)
    {i : ℕ} (hi : i < ps.length) :
    survivor (encode G).2 ids i =
      (decide (G.usable ps[i] ∧ Fresh G hi),103) := by
  have hp : i-1 < ps.length := by omega
  simp only [survivor,Cost.bind,Cost.sub,lookup_eq G ids_eq hi,lookup_eq G ids_eq hp,
    first_eq,usable_eq,Cost.conj,Fresh]
  refine Prod.ext (Bool.eq_iff_iff.mpr ?_) rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact decide_eq_true_iff.symm

theorem earlier {ps : List (Fin m)} (hs : ps.Pairwise (Earlier (digits G)))
    {i j : ℕ} (lt : i < j) (hj : j < ps.length) :
    digits G ps[i] < digits G ps[j] ∨ G.key ps[i] = G.key ps[j] ∧ ps[i] < ps[j] := by
  have h := List.pairwise_iff_get.mp hs ⟨i,by omega⟩ ⟨j,hj⟩ lt
  rw [← digits_eq]
  exact h

theorem fresh_iff {ps : List (Fin m)} (hs : ps.Pairwise (Earlier (digits G)))
    {i : ℕ} (hi : i < ps.length) :
    Fresh G hi ↔ ∀ q ∈ ps, G.key q = G.key ps[i] → ps[i] ≤ q := by
  constructor
  · intro fresh q hq same
    obtain ⟨j,rfl⟩ := List.get_of_mem hq
    have hj := j.isLt
    change G.key ps[j.val] = _ at same
    change _ ≤ ps[j.val]
    rcases lt_trichotomy j.val i with lt|eq|gt
    · have last : i-1 < i := by omega
      have eqprev : digits G ps[i-1] = digits G ps[i] := by
        have lower : digits G ps[j.val] ≤ digits G ps[i-1] := by
          rcases lt_or_eq_of_le (show j.val ≤ i-1 by omega) with small|eq
          · exact (List.pairwise_iff_get.mp hs ⟨j.val,hj⟩ ⟨i-1,by omega⟩ small).le
          · simp [eq]
        rw [digits_eq G |>.mpr same] at lower
        exact le_antisymm (List.pairwise_iff_get.mp hs ⟨i-1,by omega⟩ ⟨i,hi⟩ last).le lower
      exact ((fresh.resolve_left (by omega)) ((digits_eq G).mp eqprev)).elim
    · simp [eq]
    · have ord := earlier G hs gt hj
      exact (ord.resolve_left (fun bad => bad.ne ((digits_eq G).mpr same.symm))).2.le
  · intro least
    by_cases zero : i = 0
    · exact Or.inl zero
    right
    intro same
    have ord := earlier G hs (show i-1 < i by omega) hi
    have lt := (ord.resolve_left (fun bad => bad.ne ((digits_eq G).mpr same))).2
    exact lt.not_ge (least _ (List.getElem_mem _) same)

theorem retained_iff {ps : List (Fin m)} (hs : ps.Pairwise (Earlier (digits G)))
    (perm : ps.Perm (List.finRange m)) {i : ℕ} (hi : i < ps.length) :
    G.usable ps[i] ∧ Fresh G hi ↔ ps[i] ∈ G.retained := by
  rw [fresh_iff G hs hi,G.mem_retained]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro least
    exact le_antisymm (G.representative_le _) (least _ (perm.mem_iff.mpr (List.mem_finRange _))
      (G.key_representative _))
  · intro eq q _ same
    rw [← eq,G.representative_eq_iff.mpr same.symm]
    exact G.representative_le _

end GMP.Reduction.ArrayCode
