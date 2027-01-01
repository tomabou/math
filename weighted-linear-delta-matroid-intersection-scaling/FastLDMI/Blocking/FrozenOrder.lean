import FastLDMI.Blocking.Order
import FastLDMI.Blocking.Trim

/-!
Shrink the tight frozen table in any bottom-up order. We give in
particular the mathematical order obtained by sorting cuts by cardinality
and using their retained tips as representatives. The prefix theorem also
applies to a partial list produced by a postorder traversal.
-/

namespace FastLDMI.Blocking
open LDMI HI Finset
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  [Fintype T] [Fintype I] [Fintype R] [Field K]
  {M : Mat (Axes T I) K} {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}

abbrev Shells (T I R : Type) := List (Shell (V T I R))

def entry (v : F.Valid M d) (e : {e // e ∈ F.cuts}) : Shell (V T I R) :=
  (e.1.1,tip (Classical.choose (v.dual.proper e.1 e.2)))

theorem entry_spec (v : F.Valid M d) (e : {e // e ∈ F.cuts}) :
    (entry v e).1 = e.1.1 ∧
    ∃ j ∈ F.used, (entry v e).2 = tip j ∧ Frozen.splits (entry v e).1 j := by
  let r := Classical.choose (v.dual.proper e.1 e.2)
  obtain ⟨x,b,hr,_,out,eq⟩ := Classical.choose_spec (v.dual.proper e.1 e.2)
  refine ⟨rfl,r,hr,rfl,?_⟩
  change Frozen.splits e.val.1 r
  rw [eq]
  change Frozen.splits (insert (tip r) (slots (∅:Finset T) x b)) r
  simp [Frozen.splits,bud,tip,slots]
  exact out

def sweep (v : F.Valid M d) : Shells T I R :=
  (F.cuts.attach.map (entry v)).mergeSort (fun a b => decide (a.1.card ≤ b.1.card))

theorem sweep_mem (v : F.Valid M d) (u : Shell (V T I R)) :
    u ∈ sweep v ↔ ∃ e : {e // e ∈ F.cuts}, entry v e = u := by
  simp [sweep]

theorem sweep_complete (v : F.Valid M d) {e} (he : e ∈ F.cuts) :
    ∃ u ∈ sweep v, u.1 = e.1 := by
  let x : {e // e ∈ F.cuts} := ⟨e,he⟩
  exact ⟨entry v x,(sweep_mem v _).mpr ⟨x,rfl⟩,rfl⟩

theorem sweep_origin (v : F.Valid M d) {u} (hu : u ∈ sweep v) :
    ∃ e ∈ F.cuts, e.1 = u.1 := by
  obtain ⟨e,rfl⟩ := (sweep_mem v _).mp hu
  exact ⟨e.1,e.2,rfl⟩

theorem sweep_ordered (v : F.Valid M d) : Ordered (sweep v) := by
  constructor
  · intro u hu
    obtain ⟨e,rfl⟩ := (sweep_mem v _).mp hu
    obtain ⟨j,_,eq,inside,_⟩ := (entry_spec v e).2
    rw [eq]
    exact inside
  · have order : (sweep v).Pairwise (fun a b => a.1.card ≤ b.1.card) := by
      have h := List.pairwise_mergeSort
        (le := fun a b : Shell (V T I R) => decide (a.1.card ≤ b.1.card))
        (by intro a b c; simp only [decide_eq_true_eq]; exact le_trans)
        (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total _ _) (F.cuts.attach.map (entry v))
      simpa only [sweep,decide_eq_true_eq] using h
    have step (L : Shells T I R) (incl : ∀ u ∈ L, u ∈ sweep v)
        (p : L.Pairwise (fun a b => a.1.card ≤ b.1.card)) :
        L.Pairwise (fun a b => later a.1 b.1) := by
      induction L with
      | nil => simp
      | cons u L ih =>
        rw [List.forall_mem_cons] at incl
        rw [List.pairwise_cons] at p ⊢
        refine ⟨?_,ih incl.2 p.2⟩
        intro w hw
        have cw := p.1 _ hw
        obtain ⟨e,he,a⟩ := sweep_origin v incl.1
        obtain ⟨f,hf,b⟩ := sweep_origin v (incl.2 w hw)
        rw [← a,← b] at cw ⊢
        rcases v.laminar e he f hf with lt|gt|dis
        · exact Or.inl lt
        · exact Or.inl (eq_of_subset_of_card_le gt cw).symm.le
        · exact Or.inr dis
    exact step _ (fun _ h => h) order

theorem frozen_prefix (v : F.Valid M d) (short : t.card*d = 2*s.card)
    {L : Shells T I R} (o : Ordered L) (ok : ∀ u ∈ L, ∃ e ∈ F.cuts, e.1 = u.1) :
    let z := shrinkAll L (tightTable F d) (slots t s F.used)
    Alt z.1 ∧ (Reg M (axes t s) ↔ Reg z.1 z.2) := by
  have single (u) (hu : u ∈ L) : Single (tightTable F d) (slots t s F.used) u.1 := by
    obtain ⟨e,he,eq⟩ := ok u hu
    rw [← eq]
    exact ⟨(v.dual.proper e he).odd t s,fun _ h => (tight_saturated v short h).once e he⟩
  obtain ⟨alt,reg⟩ := shrink_correct o (tight_alt v) single
  exact ⟨alt,(tight_reg v short).trans reg⟩

theorem frozen_root (v : F.Valid M d) (short : t.card*d = 2*s.card) :
    let z := shrinkAll (sweep v) (tightTable F d) (slots t s F.used)
    Alt z.1 ∧ (Reg M (axes t s) ↔ Reg z.1 z.2) :=
  frozen_prefix v short (sweep_ordered v) (fun _ hu => sweep_origin v hu)

end
end FastLDMI.Blocking
