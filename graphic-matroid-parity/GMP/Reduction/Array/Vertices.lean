import GMP.Reduction.Array.Labels

/-! # Marking precisely the non-isolated vertices of the reduced instance -/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

def isMarked (bits : Array ℕ) (i : ℕ) :=
  Cost.bind (Cost.read bits i 0) fun x => Cost.eq x 1

def activeSlot (bits : Array ℕ) (i : ℕ) :=
  Cost.bind (Cost.div i 4) (isMarked bits)

def vertices (x : Input) (bits : Array ℕ) :=
  Cost.bind (size x.2) fun slots => mark x.1 slots (activeSlot bits) (pickup x.2)

/-- Keep the first result and the second result that reads it. -/
def together {X Y Z : Type} (p : X → Run Y) (q : X → Y → Run Z) (x : X) :=
  Cost.bind (p x) fun y => keep y (q x y)

theorem together_spec {X Y Z : Type} (p : X → Run Y) (q : X → Y → Run Z) (x : X)
    {P : Y → Prop} {Q : Z → Prop} {a b c : ℕ}
    (left : P (p x).1 ∧ (p x).2 ≤ a)
    (right : ∀ {y}, P y → Q (q x y).1 ∧ (q x y).2 ≤ b)
    (bound : a+b+1 ≤ c) :
    let z := together p q x
    P z.1.1 ∧ Q z.1.2 ∧ z.2 ≤ c := by
  have r := right left.1
  exact ⟨left.1,r.1,(Nat.add_le_add_right (Nat.add_le_add left.2 r.2) 1).trans bound⟩

/-- Return a pair of bitmaps, first the label mask, then the vertex mask. -/
abbrev flags := together labels vertices

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprMarked : ReadFlag F isMarked := by
  unfold ReadFlag isMarked
  apply letExpr
  · exact .read .index (.fst .arg) (.snd .arg) (.lit .index 0)
  exact .idx .eq (.snd .arg) (.lit .index 1)

theorem exprActive : ReadFlag F activeSlot := by
  unfold ReadFlag activeSlot
  apply letExpr
  · exact .idx .div (.snd .arg) (.lit .index 4)
  exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) exprMarked

theorem checkedVertices :
    Checked F (fun z : Input × Array ℕ => keep z (vertices z.1 z.2)) := by
  unfold vertices
  apply letKeep
  · exact .size (.snd (.fst .arg))
  have code := checkedMark (F := F) (n := fun z : (Input × Array ℕ) × ℕ => z.1.1.1)
    (m := fun z => z.2) (.fst (.fst (.fst .arg))) (.snd .arg)
    (exprActive.focus (.snd (.fst .arg))) (exprPickup.focus (.snd (.fst (.fst .arg))))
  exact Checked.output code (.split .fst .arg)

theorem checkedTogether {X Y Z : Type} {p : X → Run Y} {q : X → Y → Run Z}
    (hp : Checked F (fun x => keep x (p x)))
    (hq : Checked F (fun z : X × Y => keep z (q z.1 z.2))) :
    Checked F (fun x => keep x (together p q x)) :=
  .pipe hp (.output hq .assoc)

theorem checkedFlags : Checked F (fun x => keep x (flags x)) :=
  checkedTogether (p := labels) (q := vertices) checkedLabels checkedVertices

end Syntax

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem marked_iff {S : Finset (Fin m)} {bits : Array ℕ} (h : Represents S bits) (p : Fin m) :
    (isMarked bits p.val).1 = true ↔ p ∈ S :=
  decide_eq_true_iff.trans (h.mem p)

theorem slot_iff {bits : Array ℕ} (h : Represents G.retained bits)
    {i : ℕ} (hi : i < 4*m) :
    (activeSlot bits i).1 = true ↔ (⟨i/4,by omega⟩ : Fin m) ∈ G.retained :=
  marked_iff h ⟨i/4,by omega⟩

theorem active_iff (v : Fin n) :
    v ∈ G.active ↔ ∃ p ∈ G.retained, ∃ j < 4, atSlot (raw G p) j = v.val := by
  rw [← mem_endpoints G,List.mem_flatMap]
  constructor
  · rintro ⟨p,hp,hv⟩
    refine ⟨p,(mem_keep G).mp hp,?_⟩
    simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact ⟨0,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨2,by decide,rfl⟩
    · exact ⟨3,by decide,rfl⟩
  · rintro ⟨p,hp,j,hj,eq⟩
    refine ⟨p,(mem_keep G).mpr hp,?_⟩
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    simp only [endpoints,List.mem_cons,List.not_mem_nil,or_false]
    rcases cases with rfl|rfl|rfl|rfl
    · exact Or.inl (Fin.ext eq.symm)
    · exact Or.inr (Or.inl (Fin.ext eq.symm))
    · exact Or.inr (Or.inr (Or.inl (Fin.ext eq.symm)))
    · exact Or.inr (Or.inr (Or.inr (Fin.ext eq.symm)))

theorem vertex_hit {bits : Array ℕ} (h : Represents G.retained bits) (v : Fin n) :
    Hit (activeSlot bits) (pickup (encode G).2) (4*m) v.val ↔ v ∈ G.active := by
  rw [active_iff]
  constructor
  · rintro ⟨i,hi,yes,eq⟩
    let p : Fin m := ⟨i/4,by omega⟩
    refine ⟨p,(slot_iff G h hi).mp yes,i%4,by omega,?_⟩
    rw [← encode_at G p (j := i%4) (by omega),show 4*p.val+i%4 = i by dsimp [p]; omega]
    exact eq
  · rintro ⟨p,hp,j,hj,eq⟩
    have hi : 4*p.val+j < 4*m := by omega
    refine ⟨4*p.val+j,hi,(slot_iff G h hi).mpr ?_,(encode_at G p hj).trans eq⟩
    have same : (⟨(4*p.val+j)/4,by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
    exact same.symm ▸ hp

theorem vertices_spec {bits : Array ℕ} (h : Represents G.retained bits) :
    Represents G.active (vertices (encode G) bits).1 ∧
    (vertices (encode G) bits).2 ≤ 5+3*n+44*m := by
  have bound (i : ℕ) (_ : i < 4*m) :
      (activeSlot bits i).2 + (pickup (encode G).2 i).2 ≤ 6 := le_rfl
  obtain ⟨mask,cost⟩ := mark_spec (n := n) bound
  rw [vertices,Cost.bind,size]
  dsimp only
  rw [show (encode G).1 = n from rfl,encode_size]
  exact ⟨represents_of_mem mask.size
    (fun p => (mask.mem _ p.isLt).trans (vertex_hit G h p)),by omega⟩

/-- Both masks for the same execution, including all original endpoint visits. -/
theorem flags_spec :
    let z := flags (encode G)
    Represents G.retained z.1.1 ∧ Represents G.active z.1.2 ∧
      z.2 ≤ 83 + 47*n + 507*m := by
  exact together_spec labels vertices (encode G) (P := Represents G.retained)
    (Q := Represents G.active) (labels_spec G) (vertices_spec G) (by omega)

end GMP.Reduction.ArrayCode
