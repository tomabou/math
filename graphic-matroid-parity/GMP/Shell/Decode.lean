import GMP.Shell.Parity

/-!
# The projected path decoder

Correctness and price refer to the same checked run. A repeated gate,
including one shared across seed pairs, contributes modulo two.
-/

namespace GMP.Shell.Tape

open GMP.Cost GMP.Reduction.ArrayCode
open scoped symmDiff

variable {m : ℕ} {V : ℕ → Finset (Fin m)} {g : Array Gate} {s : Array Seed}

theorem finalCell_spec (a b : Flags) (i : ℕ) (hi : i < b.size) :
    let z := finalCell a i b
    z.1.size = b.size ∧ z.2 ≤ 9 ∧
    ∀ j, flag z.1 j =
      if i = j ∧ flag a (j+1) = true then !(flag b j) else flag b j := by
  simp only [finalCell,Cost.bind,Cost.add,branch,Cost.read]
  cases hit : flag a (i+1) with
  | false =>
    unfold flag at hit
    simp only [hit,Bool.false_eq_true,ite_false,ret]
    refine ⟨trivial,by decide,?_⟩
    intro j
    by_cases eq : i = j
    · subst j
      simp [flag,hit]
    simp [eq]
  | true =>
    unfold flag at hit
    simp only [hit,ite_true,flip_size,flip_cost]
    refine ⟨trivial,by decide,?_⟩
    intro j
    rw [flip_read hi]
    by_cases eq : i = j
    · subst j
      simp [flag,hit]
    simp [eq]

theorem flag_mask (J : Finset (Fin m)) (p : Fin m) :
    flag (GMP.mask J) p.val = decide (p ∈ J) := by
  simp [flag,GMP.mask]

theorem eq_mask {b : Flags} {J : Finset (Fin m)} (sz : b.size = m)
    (h : ∀ p : Fin m, flag b p.val = decide (p ∈ J)) :
    b = GMP.mask J := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < m
  · let p : Fin m := ⟨i,hi⟩
    have eq := (h p).trans (flag_mask J p).symm
    change flag b i = flag (GMP.mask J) i at eq
    have h1 : i < b.size := by omega
    have h2 : i < (GMP.mask J).size := by simpa
    simp only [flag,Array.getElem?_eq_getElem h1,Array.getElem?_eq_getElem h2,
      Option.getD_some] at eq ⊢
    exact congrArg some eq
  rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by simp; omega)]

theorem finish_spec (ok : Valid g V) (a : Flags) (J : Finset (Fin m)) :
    let z := loop m (finalCell a) (GMP.mask J)
    z.1 = GMP.mask (J ∆ pending V a (m+1)) ∧ z.2 ≤ 1+m*11 := by
  let T := J ∆ pending V a (m+1)
  let P := fun i (b : Flags) => b.size = m ∧ ∀ p : Fin m,
    flag b p.val = if p.val < i then decide (p ∈ T) else decide (p ∈ J)
  have init : P 0 (GMP.mask J) := ⟨GMP.size_mask J,by simp [flag_mask]⟩
  have step (i) (hi : i < m) (b) (hb : P i b) :
      P (i+1) (finalCell a i b).1 ∧ (finalCell a i b).2 ≤ 9 := by
    obtain ⟨sz,cost,cell⟩ := finalCell_spec a b i (hi.trans_eq hb.1.symm)
    refine ⟨⟨sz.trans hb.1,?_⟩,cost⟩
    intro p
    rw [cell,hb.2]
    by_cases eq : i = p.val
    · subst i
      by_cases hp : p ∈ J <;> cases hit : flag a (p.val+1) <;>
        simp [T,Finset.mem_symmDiff,leaf_spec ok a p (show m+1 ≤ m+1 from le_rfl),hp,hit]
    simp [eq,show p.val < i+1 ↔ p.val < i by omega]
  obtain ⟨h,c⟩ := loop_bound P init step
  exact ⟨eq_mask h.1 (by intro p; simpa [T] using h.2 p),c⟩

theorem decode_spec (ok : Valid g V) (ready : Ready m g s) (J : Finset (Fin m)) :
    let z := decode ((g,s),GMP.mask J)
    z.1 = GMP.mask (result V s J) ∧
    z.2 ≤ 20 + 14*m + 32*g.size + 15*s.size := by
  let len := m+1+g.size
  let first := loop s.size (feed s) (Array.replicate len false)
  let second := loop g.size (back g (m+1) g.size) first.1
  let third := loop m (finalCell second.1) (GMP.mask J)
  obtain ⟨sz,sum,c₁⟩ := feed_spec (V := V) ready
  obtain ⟨_,sum',c₂⟩ := back_spec ok sz
  obtain ⟨out,c₃⟩ := finish_spec ok second.1 J
  change pending V second.1 (m+1) = pending V first.1 first.1.size at sum'
  change first.1.size = len at sz
  rw [sz,sum] at sum'
  rw [sum'] at out
  change first.2 ≤ _ at c₁
  change second.2 ≤ _ at c₂
  change third.2 ≤ _ at c₃
  simp only [decode,Cost.bind,size,GMP.size_mask,Cost.add,sweeps,alloc]
  refine ⟨out,?_⟩
  change 1+(1+(1+(1+(1+(1+3*len+(first.2+(second.2+third.2+1)+1)+1)+1)+1)+1)+1)+1 ≤ _
  unfold len
  omega

def routine : Routine (ZMod 2) In Flags := ⟨decode,checkedDecode⟩

end GMP.Shell.Tape
