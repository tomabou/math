import GMP.Shell.SiblingKey

/-!
# Directory of candidate copies of each shell step

For a positive zero-copy name `g`, the two offsets at `g` and
`g+1` delimit the complete list. The names are first-slot names.
In particular the two slots of a central record are not enumerated
as if they were different candidates.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

namespace Siblings

def pack (a : Array Meta) (s : Array ℕ) (n len : ℕ) : Run Siblings :=
  Cost.bind (tabulate len (sourceAt s n)) fun ids =>
  Cost.bind (group (key a n) ids n) fun r =>
  Cost.bind (tabulate len (itemAt r.2 n)) fun items =>
  ret (r.1,items)

def build (a : Array Meta) (s : Array ℕ) : Run Siblings :=
  Cost.bind (size a) fun n =>
  Cost.bind (size s) fun k =>
  Cost.bind (Cost.add n k) fun len =>
  pack a s n len

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]
  {a : E → Array Meta} {s : E → Array ℕ} {n len : E → ℕ}

theorem checkedPack (ha : View F a) (hs : View F s) (hn : View F n) (hl : View F len) :
    Checked F (fun x => keep x (pack (a x) (s x) (n x) (len x))) := by
  have first := checkedTabulate (readSource.focus (.pair hs hn)) hl
  have second := checkedGroup (E := E × Array ℕ) (readKey.focus
    (.comp (.fst .arg) (.pair ha hn))) (.snd .arg) (.comp (.fst .arg) hn)
  have third := checkedTabulate (E := (E × Array ℕ) × Groups) (readItem.focus
    (.pair (.snd (.snd .arg)) (.comp (.fst (.fst .arg)) hn))) (.comp (.fst (.fst .arg)) hl)
  have mv : Move F (fun z : ((E × Array ℕ) × Groups) × Array ℕ =>
      (z.1.1.1,z.1.2.1,z.2)) := by certify_cost
  exact .pipe first (.pipe second (.pipe third (.value mv)))

theorem checkedBuild (ha : View F a) (hs : View F s) :
    Checked F (fun x => keep x (build (a x) (s x))) := by
  unfold build
  apply letKeep
  · exact .size ha
  apply letKeep
  · exact .size (.comp (.fst .arg) hs)
  apply letKeep
  · certify_cost
  have h := checkedPack (E := ((E × ℕ) × ℕ) × ℕ)
    (.comp (.fst (.fst (.fst .arg))) ha) (.comp (.fst (.fst (.fst .arg))) hs)
    (.snd (.fst (.fst .arg))) (.snd .arg)
  exact .output h (.split (.comp .fst (.comp .fst .fst)) .arg)

end Syntax

structure Listed (a : Array Meta) (s : Array ℕ) (r : Siblings) : Prop where
  offsets : r.1.size = a.size
  size : r.2.size = a.size+s.size
  valid : ∀ g, g+1 < a.size →
    load r.1 g ≤ load r.1 (g+1) ∧ load r.1 (g+1) ≤ r.2.size
  list : ∀ g, 0 < g → g+1 < a.size → Groups.slice r g = order a s g

variable {a : Array Meta} {s : Array ℕ} {r : Siblings} {g : ℕ}

theorem build_spec (a : Array Meta) (s : Array ℕ) (pos : 0 < a.size) :
    Listed a s (build a s).1 ∧ (build a s).2 ≤ 40 + 116*a.size + 94*s.size := by
  let n := a.size
  let len := n+s.size
  let ids := tabulate len (sourceAt s n)
  let p := group (key a n) ids.1 n
  let out := tabulate len (itemAt p.1.2 n)
  have h : Valid (key a n) ids.1 n 10 := fun i _ => key_spec a pos i
  obtain ⟨first,c₁⟩ := source_spec s n
  obtain ⟨second,c₂⟩ := group_spec h
  change ids.1.toList = source s n at first
  change Grouped (key a n) ids.1.toList n p.1 at second
  have sz : ids.1.size = len := by rw [← Array.length_toList,first,source_length]
  have len' : p.1.2.size = len := by rw [second.size,first,source_length]
  have eq := item_spec p.1.2 n
  rw [len'] at eq
  obtain ⟨third,c₃⟩ := eq
  change out.1.toList = p.1.2.toList.map (remove n) at third
  have output : out.1.size = len := by
    rw [← Array.length_toList,third,List.length_map,Array.length_toList,len']
  have proof : Listed a s (p.1.1,out.1) := by
    refine ⟨second.offsets.size,output,?_,?_⟩
    · intro g hg
      simp only [second.offsets.atDigit g (by omega),second.offsets.atDigit _ hg,output]
      exact ⟨Buckets.offset_mono _ _ (Nat.le_succ g),
        (Buckets.offset_le _ _ _).trans (by rw [Array.length_toList,sz])⟩
    · intro g hg bound
      have block := second.slice bound
      rw [first] at block
      simp only [Groups.slice,third,← List.map_take,← List.map_drop]
      exact (congrArg (List.map (remove n)) block).trans (bucket a s hg (by omega))
  change ids.2 ≤ _ at c₁
  change p.2 ≤ _ at c₂
  change out.2 ≤ _ at c₃
  refine ⟨proof,?_⟩
  change 1+(1+(1+(ids.2+(p.2+(out.2+0+1)+1)+1)+1)+1)+1 ≤ _
  unfold len n at *
  omega

theorem Listed.length (h : Listed a s r) (hg : 0 < g) (bound : g+1 < a.size) :
    (order a s g).length = load r.1 (g+1) - load r.1 g := by
  rw [← h.list g hg bound,Groups.slice,List.length_drop,List.length_take,
    Array.length_toList,min_eq_left (h.valid _ bound).2]

theorem Listed.item (h : Listed a s r) (hg : 0 < g) (bound : g+1 < a.size)
    (i : ℕ) (hi : i < (order a s g).length) :
    (order a s g)[i]? = some (load r.2 (load r.1 g+i)) := by
  have len := h.length hg bound
  have lim := (h.valid _ bound).2
  rw [← h.list g hg bound,Groups.slice,List.getElem?_drop,List.getElem?_take,
    ite_eq_left (by omega),get_load _ _ (by omega)]

theorem Listed.first (h : Listed a s r) (hg : 0 < g) (bound : g+1 < a.size) :
    load r.2 (load r.1 g) = g := by
  have eq := h.item hg bound 0 (by simp [order])
  exact (Option.some.inj eq).symm

end Siblings
end GMP.Shell
