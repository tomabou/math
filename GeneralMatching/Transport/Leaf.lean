import GeneralMatching.Transport.ThinTime

/-! 森に残る葉の存在と、次数表の先頭の読み取り。 -/
namespace GM.Leaves
open WM WM.Root WM.BinaryNear WM.Near
open Finset
noncomputable section

variable {l : ListE} {e : Item} {v : ℕ} {F : Finset Item}

def swap (e : Item) : Item := (number e,dst e,src e,wt e)
def Hit (e : Item) (v : ℕ) := v = front e ∨ v = back e

inductive Walk (l : ListE) : ℕ → Finset Item → Prop where
  | empty (v : ℕ) : Walk l v ∅
  | step {u v F e} : Walk l u F → e ∈ l → e ∉ F →
      ((u = front e ∧ v = back e) ∨ (u = back e ∧ v = front e)) →
      Walk l v (insert e F)

theorem Walk.sub (h : Walk l v F) : F ⊆ l.toFinset := by
  induction h with
  | empty => exact empty_subset _
  | step _ he _ _ ih => exact insert_subset (List.mem_toFinset.mpr he) ih

theorem Walk.flat (h : Walk l v F) (p : ℕ → ℝ) (hp : ∀ i ∈ F, gap p i = 0)
    (i : Item) (hi : i ∈ F) (w : ℕ) (hw : Hit i w) : p w = p v := by
  induction h with
  | empty => simp at hi
  | @step u v F e h he ne step ih =>
    have eq := sub_eq_zero.mp (hp _ (mem_insert_self e F))
    have hu : p u = p v := by
      rcases step with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eq
      · exact eq.symm
    rcases mem_insert.mp hi with rfl|hi
    · rcases hw with rfl|rfl <;> rcases step with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
        rw [hv] <;> first | exact eq | exact eq.symm
    · exact (ih (fun j hj => hp j (mem_insert_of_mem hj)) hi).trans hu

/-- A maximal trail cannot return to an earlier vertex because a potential
can separate its last edge from the whole earlier part. -/
theorem leaf (hf : Free l) (hn : l ≠ []) :
    ∃ e ∈ l, Peel.single l e ∨ Peel.single (l.map swap) (swap e) := by
  classical
  let A := l.toFinset.powerset.filter (fun T => ∃ v, Walk l v T)
  have mem {v T} (w : Walk l v T) : T ∈ A :=
    mem_filter.mpr ⟨mem_powerset.mpr w.sub,v,w⟩
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
  have first : Walk l (back i) {i} := .step (.empty _) hi (by simp) (.inl ⟨rfl,rfl⟩)
  obtain ⟨T,hT,best⟩ := exists_max_image A Finset.card ⟨_,mem first⟩
  obtain ⟨v,hv⟩ := (mem_filter.mp hT).2
  cases hv with
  | empty =>
    have := best _ (mem first)
    simp at this
  | @step u v F e w he ne ends =>
    obtain ⟨p,hp⟩ := hf (fun j => if j=e then 1 else 0)
    have hgap : p (front e) ≠ p (back e) := by
      have h := hp e he
      rw [gap,if_pos rfl] at h
      exact fun eq => one_ne_zero (h.symm.trans (sub_eq_zero.mpr eq))
    have diff : p v ≠ p u := by
      rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hgap.symm
      · exact hgap
    have uniform (j : Item) (hj : j ∈ F) : gap p j = 0 := by
      rw [hp j (List.mem_toFinset.mp (w.sub hj)), if_neg (fun eq : j = e => ne (eq ▸ hj))]
    have only (j : Item) (hj : j ∈ l) (hit : Hit j v) : j = e := by
      by_contra nj
      have fresh : j ∉ insert e F := by
        intro hm
        exact diff (w.flat p uniform j ((mem_insert.mp hm).resolve_left nj) v hit)
      have cur := Walk.step w he ne ends
      obtain ⟨v',next⟩ : ∃ v', Walk l v' (insert j (insert e F)) := by
        rcases hit with a|b
        · exact ⟨_,cur.step hj fresh (.inl ⟨a,rfl⟩)⟩
        · exact ⟨_,cur.step hj fresh (.inr ⟨b,rfl⟩)⟩
      have := best _ (mem next)
      rw [card_insert_of_notMem fresh] at this
      omega
    refine ⟨e,he,?_⟩
    rcases ends with ⟨_,rfl⟩|⟨_,rfl⟩
    · right
      intro j hj eq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      exact congrArg swap (only k hk (.inr (congrArg Direct.right (show dst e=dst k from eq.symm))))
    · exact .inl (fun j hj eq => only j hj (.inl (congrArg Direct.left eq.symm)))

variable {n : ℕ} {r : Peel.Rows} {p : Near.Ends}

theorem read_row (hr : Peel.Rep n r l) (he : Trie.summary r.2 = some p) :
    ∃ e ∈ l, Peel.single l e ∧ ends e = p := by
  obtain ⟨u,hu,hh⟩ := hr.built.mem (fun x y => by cases x <;> simp [Trie.first]) he
  rw [hr.marks u hu,Peel.flag] at hh
  split at hh
  · next hx =>
    obtain ⟨e,hrow⟩ := List.length_eq_one_iff.mp
      (of_decide_eq_true hx : (Peel.row u l).length=1)
    obtain ⟨hm,hs⟩ := Peel.mem_row.mp (show e ∈ Peel.row u l by simp [hrow])
    refine ⟨e,hm,?_,?_⟩
    · intro j hj eq
      have h := Peel.mem_row.mpr ⟨hj,eq.trans hs⟩
      simpa [hrow] using h
    · rw [← Option.some.inj hh]
      simp [ends,Peel.count,hrow,hs]
  · contradiction

theorem no_row (hr : Peel.Rep n r l) (hl : l.Nodup) (he : Trie.summary r.2 = none)
    (hm : e ∈ l) (hs : src e < 2^n) : ¬ Peel.single l e := by
  intro h
  have hnd : (Peel.row (src e) l).Nodup := hl.filter _
  have hrow : Peel.row (src e) l = [e] := by
    have hmem : e ∈ Peel.row (src e) l := Peel.mem_row.mpr ⟨hm,rfl⟩
    have empty : (Peel.row (src e) l).erase e = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j hj
      obtain ⟨ha,hb⟩ := Peel.mem_row.mp (List.mem_of_mem_erase hj)
      exact hnd.not_mem_erase (h j ha hb ▸ hj)
    have eq := List.perm_cons_erase hmem
    rw [empty] at eq
    exact List.perm_singleton.mp eq
  have flag := hr.marks _ hs
  rw [Peel.no_mark hr.built he] at flag
  simp [Peel.flag,Peel.count,hrow] at flag

end
end GM.Leaves
