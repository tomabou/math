import GeneralMatching.Peeling.Select

/-! 辺数回で次数一の点を尽くす。取り除いた辺には補間を拡張できる。 -/
namespace GM.Peel
open Finset
noncomputable section

variable {g : Ends} {V E S T R U A B H I W : Nodes} {i j a b u v e n k : ℕ}
  {l : Ports} {q : List Ports}
open WM
open WM.Near.Peel (Rows blank flag change read write no_mark)

abbrev First := Board × Choice

def takeOne (n : ℕ) (s : First) (i e : ℕ) : First :=
  let p := entry n s.1 e
  (edit false n s.1 p,claim n s.2 i e (other p i))

def step (n : ℕ) (s : First) : First :=
  (Trie.summary s.1.1.2).elim s (fun p => takeOne n s p.1 p.2)

def strip (n : ℕ) (l : List Item) :=
  l.foldl (fun s _ => step n s) (load n l,initial)

structure FirstInv (g : Ends) (E : Nodes) (n : ℕ) (s : First) (U A B : Nodes) : Prop where
  sub : U ⊆ E
  table : Stored g n U s.1
  same : Independent g E ↔ Independent g U
  picked : Selected g E n s.2 A B
  guard : Covered g A (E\U)
  free : Disjoint (seen g U) B

theorem restore (clean : Loopless g E) (he : e ∈ E) (hi : g.atVertex e i)
    (last : i ∉ seen g (E.erase e)) : Independent g E ↔ Independent g (E.erase e) := by
  refine ⟨fun h => h.sub (erase_subset ..),?_⟩
  intro h w
  obtain ⟨p,hp⟩ := h w
  obtain ⟨j,a⟩ := hi.exists
  have ne := open_edge clean he a
  refine ⟨Function.update p i (w e-p j),fun d hd => ?_⟩
  by_cases eq : d = e
  · subst d
    rw [a.eval,Function.update_self,Function.update_of_ne ne.symm,sub_add_cancel]
  have hm := mem_erase.mpr ⟨eq,hd⟩
  have neq (v) (hv : v ∈ seen g (E.erase e)) : v ≠ i := fun t => last (t ▸ hv)
  rw [Function.update_of_ne (neq _ (seen_left hm)),Function.update_of_ne (neq _ (seen_right hm))]
  exact hp d hm

theorem first_start {w : List Item} (ft : Fit g n E) (c : Catalog E (row g) w) :
    FirstInv g E n (load n w,initial) E ∅ ∅ :=
  ⟨Subset.rfl,stored_load ft c,Iff.rfl,selected_initial ..,by simp [Covered],by simp⟩

variable {s : First}

theorem FirstInv.remove (h : FirstInv g E n s U A B) (ft : Fit g n E)
    (hs : Trie.summary s.1.1.2 = some (i,e)) :
    e ∈ U ∧ ∃ A' B', FirstInv g E n (step n s) (U.erase e) A' B' := by
  obtain ⟨he,ha,hv⟩ := h.table.tip hs
  obtain ⟨j,t⟩ := ha.exists
  have a := disjoint_left.mp h.free (mem_seen.mpr ⟨_,he,ha⟩)
  have b := disjoint_left.mp h.free (mem_seen.mpr ⟨_,he,t.right⟩)
  obtain ⟨A',B',ch,left,_,_,bd,p⟩ := h.picked.next ft (h.sub he) t a b
  simp only [step,hs,Option.elim,takeOne,h.table.get he,other_eq t]
  refine ⟨he,_,_,⟨(erase_subset ..).trans h.sub,h.table.remove he,
    h.same.trans (restore h.table.clean he ha hv),ch,?_,?_⟩⟩
  · intro u hu
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hu
    by_cases eq : u=e
    · exact p _ (mem_singleton.mpr eq)
    exact h.guard.mono left _ (mem_sdiff.mpr ⟨hm,fun hw => hn (mem_erase.mpr ⟨eq,hw⟩)⟩)
  · apply disjoint_left.mpr
    intro v hm hk
    rcases mem_insert.mp (bd hk) with rfl|hd
    · exact hv hm
    exact disjoint_left.mp h.free (sub_seen (erase_subset ..) hm) hd

theorem strip_steps (ft : Fit g n E) (w : List Item) (h : FirstInv g E n s U A B)
    (fuel : U.card ≤ w.length ∨ Trie.summary s.1.1.2 = none) :
    let v := w.foldl (fun s _ => step n s) s
    ∃ R A' B', FirstInv g E n v R A' B' ∧ ∀ i ∈ seen g R, deg g R i ≠ 1 := by
  induction w generalizing s U A B with
  | nil =>
    refine ⟨_,_,_,h,?_⟩
    rcases fuel with f|f
    · have eq : U = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero f)
      simp [eq,seen]
    exact h.table.stalled f
  | cons d w ih =>
    rw [List.foldl_cons]
    cases eq : Trie.summary s.1.1.2 with
    | none =>
      rw [show step n s = s by rw [step,eq]; rfl]
      exact ih h (.inr eq)
    | some p =>
      obtain ⟨i,e⟩ := p
      obtain ⟨he,A',B',hx⟩ := h.remove ft eq
      have le := fuel.resolve_right (by rw [eq]; simp)
      exact ih hx (.inl (by rw [card_erase_of_mem he]; rw [List.length_cons] at le; omega))

end
end GM.Peel
