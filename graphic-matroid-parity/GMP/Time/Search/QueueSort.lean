import GMP.Time.Search.StartQueue

/-!
# Comparison sorting with no dependence on the range of the keys

The sorting routine costs O(t log(2t)) on t keys, including the
construction of the tournament. The comparison theorem is stated
as an equality to the sorted multiset, retaining all multiplicity.
-/

namespace GMP.Search.Tournament

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Structures.Generation

def ordered (s : Multiset ℕ) := s.sort (· ≤ ·)

def after (q : Queue) : ℕ → Queue
  | 0 => q
  | k+1 => (pop (after q k)).1.1

def cost (n : ℕ) := 30+n*(74+40*Time.width n)

variable {n i : ℕ} {q : Queue} {s : Multiset ℕ} {ys : List ℕ}

theorem take_step (h : Holds n n q s) (out : ordered s = ys) (nonempty : ys ≠ []) :
    ∃ t, Holds n n (pop q).1.1 t ∧ ys = ((pop q).1.2.1-1) :: ordered t ∧
      (takeMin (q,i)).2 ≤ 15+20*Time.width n := by
  have ne : s ≠ 0 := by
    rintro rfl
    exact nonempty (out.symm.trans (Multiset.sort_zero _))
  obtain ⟨t,ok,eq,low,bill⟩ := h.remove ne
  refine ⟨t,ok,?_,?_⟩
  · rw [← out,eq,ordered,Multiset.sort_cons _ _ _ low]
    rfl
  simp only [takeMin,Cost.bind,Cost.sub,ret]
  omega

theorem remaining (h : Holds n n q s) (out : ordered s = ys)
    (i : ℕ) (hi : i ≤ ys.length) :
    ∃ t, Holds n n (after q i) t ∧ ordered t = ys.drop i := by
  induction i with
  | zero => exact ⟨s,h,by simp [out]⟩
  | succ i ih =>
    obtain ⟨t,ok,list⟩ := ih (by omega)
    rw [List.drop_eq_getElem_cons hi] at list
    obtain ⟨u,ready,same,_⟩ := take_step (i := i) ok list (by simp; exact hi)
    exact ⟨u,ready,(List.cons.inj same).2.symm⟩

theorem extract_spec (h : Holds n n q s) (out : ordered s = ys) (len : ys.length = n) :
    (extract (n,q)).1.2.toList = ys ∧ (extract (n,q)).2 ≤ 3+n*(22+20*Time.width n) := by
  let g := fun i : ℕ => ys[i]?.getD 0
  have run : Tables.Stepped takeMin (after q) n g (15+20*Time.width n) := by
    intro i hi
    rw [← len] at hi
    obtain ⟨t,ok,list⟩ := remaining h out i hi.le
    rw [List.drop_eq_getElem_cons hi] at list
    obtain ⟨_,_,same,charge⟩ := take_step (i := i) ok list (by simp; exact hi)
    refine ⟨?_,charge⟩
    simp only [takeMin,Cost.bind,Cost.sub,ret,g,List.getElem?_eq_getElem hi,Option.getD_some,
      after,(List.cons.inj same).1]
  obtain ⟨_,reads,bill⟩ := run.spec 0
  rw [show 15+20*Time.width n+7 = 22+20*Time.width n by omega] at bill
  change Reads (extract (n,q)).1.2 n g at reads
  refine ⟨List.ext_getElem (by simp [reads.1,len]) ?_,bill⟩
  intro i hl hr
  have ht : i < n := hr.trans_eq len
  have eq := reads.2 i ht
  rw [← Array.getElem?_toList,List.getElem?_eq_getElem hl] at eq
  simpa [g,hr] using eq

theorem sort_spec (a : Array ℕ) :
    (sort a).1.toList = ordered ↑a.toList ∧ (sort a).2 ≤ cost a.size := by
  obtain ⟨eq,ok,bill⟩ := batch_spec a
  obtain ⟨list,bound⟩ := extract_spec ok rfl (by simp [ordered])
  have packed : (batch a).1 = (a.size,(batch a).1.2) := Prod.ext eq rfl
  simp only [sort,Cost.bind,ret]
  rw [packed]
  refine ⟨list,?_⟩
  unfold cost
  ring_nf at bound bill ⊢
  omega

theorem sorted (a : Array ℕ) : (sort a).1.toList.Pairwise (· ≤ ·) := by
  rw [(sort_spec a).1]
  exact Multiset.pairwise_sort _ _

theorem perm (a : Array ℕ) : (sort a).1.toList.Perm a.toList := by
  rw [(sort_spec a).1,← Multiset.coe_eq_coe]
  exact Multiset.sort_eq _ _

end GMP.Search.Tournament

