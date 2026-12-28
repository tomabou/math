import GMP.Shell.Layout

/-!
# Maximum scanned heights and stable ranges for the zero copies
-/

namespace GMP.Shell.Layout

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Directory := Groups × Array ℕ

def maxCell (a : Table) (ℓ i : ℕ) (t : Array ℕ) :=
  Cost.bind (Cost.read a i Position.blank) fun p =>
  branch (ret p.scanned) (fun _ =>
    Cost.bind (Cost.read a p.shell Position.blank) fun b =>
    Cost.bind (Cost.sub ℓ b.level) fun tip =>
    Cost.bind (Cost.sub p.level tip) fun j =>
    Cost.bind (Cost.read t p.shell 0) fun old =>
    branch (Cost.lt old j) (fun _ => Cost.write t p.shell j) (fun _ => ret t))
    (fun _ => ret t)

def heights (a : Table) (ℓ n : ℕ) :=
  Cost.bind (alloc n 0) fun t => loop n (maxCell a ℓ) t

def classify (a : Table) (m n : ℕ) :=
  Cost.bind (tabulate m ret) fun ids => group (digit a) ids n

def summarize (a : Table) (m ℓ n : ℕ) : Run Directory :=
  Cost.bind (classify a m n) fun blocks =>
  Cost.bind (heights a ℓ n) fun maxs =>
  ret (blocks,maxs)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]
  {a : E → Table} {m ℓ n : E → ℕ}

theorem readDigit : ReadDigit F digit := by
  dsimp only [ReadDigit]
  certify_cost

theorem checkedMaxCell (ha : View F a) (hl : View F ℓ) :
    Checked F (fun z : ℕ × E × Array ℕ =>
      keep z.2.1 (maxCell (a z.2.1) (ℓ z.2.1) z.1 z.2.2)) := by
  unfold maxCell
  apply letKeep
  · exact .read Position.scalar (.comp (.fst (.snd .arg)) ha) (.fst .arg)
      (.lit Position.scalar Position.blank)
  apply branchKeep
  · certify_cost
  · apply letKeep
    · exact .read Position.scalar (.comp (.fst (.snd (.fst .arg))) ha)
        (.fst (.snd (.snd .arg))) (.lit Position.scalar Position.blank)
    apply letKeep
    · exact .idx .sub (.comp (.fst (.snd (.fst (.fst .arg)))) hl) (.fst (.snd .arg))
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply branchKeep
    · certify_cost
    · apply editKeep <;> certify_cost
    · exact .value (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .snd)))))
  · exact .value (.comp .fst .snd)

theorem checkedHeights (ha : View F a) (hl : View F ℓ) (hn : View F n) :
    Checked F (fun z => keep z (heights (a z) (ℓ z) (n z))) :=
  .pipe (.extend .index hn (.lit .index 0))
    (checkedLoop (S := Array ℕ) (body := fun i z => maxCell (a z) (ℓ z) i)
      hn (checkedMaxCell ha hl))

theorem checkedClassify (ha : View F a) (hm : View F m) (hn : View F n) :
    Checked F (fun z => keep z (classify (a z) (m z) (n z))) := by
  have groups := checkedGroup (E := E × Array ℕ)
    (readDigit.focus (.comp (.fst .arg) ha)) (.snd .arg) (.comp (.fst .arg) hn)
  exact .pipe (checkedIds hm) (.output groups (.split .fst .arg))

theorem checkedSummarize (ha : View F a) (hm : View F m) (hl : View F ℓ) (hn : View F n) :
    Checked F (fun z => keep z (summarize (a z) (m z) (ℓ z) (n z))) := by
  have second := checkedHeights (E := E × Groups) (.comp (.fst .arg) ha)
    (.comp (.fst .arg) hl) (.comp (.fst .arg) hn)
  exact .pipe (checkedClassify ha hm hn) (.pipe second (.value .assoc))

end Syntax

structure Tall (a : Table) (ℓ i : ℕ) (t : Array ℕ) : Prop where
  size : t.size = a.size
  contents : ∀ H < a.size, load t H = depth a ℓ H i

structure Summary (a : Table) (m ℓ : ℕ) (b : Directory) : Prop where
  grouped : Grouped (digit a) (List.range m) a.size b.1
  heights : Tall a ℓ a.size b.2

variable {a : Table} {m ℓ n : ℕ}

theorem maxCell_spec (fit : Fits a m ℓ) (i : ℕ) (hi : i < a.size) (t : Array ℕ)
    (h : Tall a ℓ i t) :
    Tall a ℓ (i+1) (maxCell a ℓ i t).1 ∧ (maxCell a ℓ i t).2 ≤ 14 := by
  have lim := fit.names i hi
  let H := owner a i
  let j := step a ℓ i
  have inb : H < t.size := by rw [h.size]; exact lim
  by_cases scan : (atName a i).scanned = true
  · by_cases less : load t H < j
    · have eq : maxCell a ℓ i t = (t.setIfInBounds H j,14) := by
        simp only [H,j,step,height,owner,atName,Position.readAt,load] at scan less ⊢
        simp [maxCell,Cost.bind,Cost.read,branch,Cost.sub,Cost.lt,ret,scan,less,Cost.write]
      rw [eq]
      refine ⟨⟨Array.size_setIfInBounds.trans h.size,?_⟩,le_rfl⟩
      intro K hk
      simp only [load_write _ _ _ _ inb,depth,scan,and_true]
      by_cases same : H = K
      · subst K
        rw [← h.contents _ lim]
        simp only [show owner a i = H by rfl,ite_true]
        exact (max_eq_right less.le).symm
      simp [H] at same
      simp [H,same,h.contents _ hk]
    have eq : maxCell a ℓ i t = (t,13) := by
      simp only [H,j,step,height,owner,atName,Position.readAt,load] at scan less ⊢
      simp [maxCell,Cost.bind,Cost.read,branch,Cost.sub,Cost.lt,ret,scan,less]
    rw [eq]
    refine ⟨⟨h.size,?_⟩,by simp⟩
    intro K hk
    rw [depth,← h.contents _ hk]
    split
    · next ok =>
      have same : H = K := ok.1
      subst K
      exact (max_eq_left (not_lt.mp less)).symm
    rfl
  have eq : maxCell a ℓ i t = (t,3) := by
    unfold atName Position.readAt at scan
    simp [maxCell,Cost.bind,Cost.read,branch,ret,scan]
  rw [eq]
  exact ⟨⟨h.size,fun K hk => by rw [depth]; simp [scan,h.contents _ hk]⟩,by simp⟩

theorem heights_spec (fit : Fits a m ℓ) :
    Tall a ℓ a.size (heights a ℓ a.size).1 ∧ (heights a ℓ a.size).2 ≤ 3 + 19*a.size := by
  have init : Tall a ℓ 0 (Array.replicate a.size 0) :=
    ⟨Array.size_replicate,fun H _ => by rw [load_replicate,depth]⟩
  obtain ⟨ok,c⟩ := loop_bound (Tall a ℓ) init (maxCell_spec fit)
  exact ⟨ok,by simp only [heights,Cost.bind,alloc]; omega⟩

theorem classify_spec (fit : Fits a m ℓ) :
    Grouped (digit a) (List.range m) a.size (classify a m a.size).1 ∧
      (classify a m a.size).2 ≤ 29+22*a.size+61*m := by
  obtain ⟨ids,c₁⟩ := ids_spec m
  have valid : Valid (digit a) (tabulate m ret).1 a.size 6 := by
    intro i hi
    rw [ids,List.mem_range] at hi
    exact ⟨digit_bound fit i hi,le_rfl⟩
  obtain ⟨ok,c₂⟩ := group_spec valid
  rw [ids] at ok
  rw [← Array.length_toList (xs := (tabulate m ret).1),ids,List.length_range] at c₂
  exact ⟨ok,by simp only [classify,Cost.bind]; omega⟩

theorem summarize_spec (fit : Fits a m ℓ) :
    Summary a m ℓ (summarize a m ℓ a.size).1 ∧
      (summarize a m ℓ a.size).2 ≤ 34+41*a.size+61*m := by
  obtain ⟨ok,c₁⟩ := classify_spec fit
  obtain ⟨ht,c₂⟩ := heights_spec fit
  exact ⟨⟨ok,ht⟩,by simp only [summarize,Cost.bind,ret]; omega⟩

end GMP.Shell.Layout
