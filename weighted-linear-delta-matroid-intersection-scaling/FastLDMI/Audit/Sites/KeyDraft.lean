import FastLDMI.Audit.Sites.KeyTail
import FastLDMI.Audit.Sites.StampedSplit

/-!
At the large-star boundary the prefix uses direct stamps, the middle
uses a local survey, and the tail uses a normalized splitter. They
share one sparse membership convention. The only additional mask
for the many-source computation is explicitly produced by `remaining`.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse Coast
variable {P N R : List (Card V K)} {l r xs : List V} {z : Buffer V}
    {X : Card V K} {bit : V → Bool}

omit [Field K] in
theorem Directs.last (v : Directs (R ++ [X])) : Cards R ∧ Direct X.keys :=
  ⟨(Directs.cards (P:=R) (fun a w => v a (List.mem_append_left _ w))),v X (by simp)⟩

omit [DecidableEq V] [Field K] in
theorem peel_labels (R : List (Card V K)) (X : Card V K) :
    (peel (labels R ++ [X.label])).time = (peel (R ++ [X])).time := by
  simp [peel_time,TF.emitCost_eq,labels]

omit [DecidableEq V] [Field K] in
theorem concat_labels (R P N : List (Card V K)) :
    let q := concat R P N
    let w := concat (labels R) (labels P) (labels N)
    labels q.result = w.result ∧ q.time = w.time := by
  simp [concat_exact,TF.emitCost_eq,labels]

omit [Field K] in
theorem concat_cards (a : Cards R) (b : Cards P) (c : Cards N) :
    Cards (concat R P N).result := by
  simpa only [concat_exact,Cards,List.forall_mem_append] using And.intro (And.intro a b) c

variable [Fintype V] [DecidableEq K] {q : V → V} {A : Site V K} {p : V}
    {H : Finset V} {J : List (Label V K)}

inductive DraftKeys (z : Buffer V) (d : Axis V) (k : ℕ) (l r : List V) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H : Finset V) :
    List (Card V K) → (V → Bool) → List V → ℕ → Prop
  | run {R L X P N s t i j u y} :
      GaleKeys z d (p::l) r h B A.zone (pivot d p K).val R t i →
      (peel R).result = some (L,X) →
      PourKeys z q B t (B p) P s j →
      SplitKeys z q B k s.rows ∅ N u →
      y = remaining d X.keys H →
      DraftKeys z d k l r h q B A p H (concat L P N).result y.val.1 y.val.2
        ((pivot d p K).time+i+j+u+y.time+(peel R).time+(concat L P N).time+draftFee)

theorem draft_keys (z : Buffer V) (x : DraftRows d k l r h q B A p H J xs m) :
    ∃ W bit, DraftKeys z d k l r h q B A p H W bit xs m ∧ labels W = J := by
  cases x with
  | @run R L X P N s t i j u y e v b =>
    obtain rfl := peel_iff.mp e
    obtain ⟨I,g,a⟩ := gale_keys z y
    obtain ⟨L',Z,w,rfl,c⟩ := List.map_eq_append_iff.mp a
    obtain ⟨X',rfl,rfl⟩ := List.map_eq_singleton_iff.mp c
    subst I
    have h := g.exact.2.last.2
    obtain ⟨P',s',w,rfl,rfl⟩ := pour_keys z v
    obtain ⟨N',o,rfl⟩ := split_keys z b
    have d' : (remaining d X'.keys H).val.2 = (without d X'.label.site.zone H).val.2 :=
      congrArg Prod.snd (remaining_exact h d H).1
    have f : (remaining d X'.keys H).time = (without d X'.label.site.zone H).time :=
      (remaining_exact h d H).2
    rw [← d',← f,peel_labels L' X',← (concat_labels L' P' N').2]
    exact ⟨_,_,.run g (peel_iff.mpr rfl) w o rfl,(concat_labels _ _ _).1⟩

theorem DraftKeys.exact (x : DraftKeys z d k l r h q B A p H R bit xs m) :
    DraftRows d k l r h q B A p H (labels R) xs m ∧ Cards R ∧
      Mask.Shows (.dense bit) xs.toFinset := by
  cases x with
  | @run R L X P N s t i j u y g e v b f =>
    obtain rfl := peel_iff.mp e
    subst y
    obtain ⟨a,c⟩ := g.exact
    obtain ⟨w,h⟩ := c.last
    obtain ⟨i,j,_⟩ := v.exact
    obtain ⟨o,m⟩ := b.exact
    refine ⟨?_,concat_cards w j m,remaining_shows h d H⟩
    have d' : (remaining d X.keys H).val.2 = (without d X.label.site.zone H).val.2 :=
      congrArg Prod.snd (remaining_exact h d H).1
    have t' : (remaining d X.keys H).time = (without d X.label.site.zone H).time :=
      (remaining_exact h d H).2
    rw [d',t',← peel_labels L X,(concat_labels _ _ _).1,(concat_labels _ _ _).2]
    simp only [labels,List.map_append,List.map_cons,List.map_nil] at a
    exact .run a (peel_iff.mpr rfl) i o

end FastLDMI.Audit.Sites
