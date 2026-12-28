import GMP.Greedy.Find

/-! # Resolving both endpoint colors in each of the two slots -/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Endpoints (n : ℕ) := Fin n × Fin n

def side (parents : Array ℕ) (e : Edge) :=
  Cost.bind (root parents e.1) fun x =>
  Cost.bind (root parents e.2) fun y => ret (x,y)

def locate (parents : Array ℕ) (p : Pair) :=
  Cost.bind (side parents p.1) fun e =>
  Cost.bind (side parents p.2) fun f => ret (e,f)

variable {n : ℕ} {d : Cells} {c : Color n}

def colors (c : Color n) (e : Endpoints n) : Endpoints n := (c e.1,c e.2)

theorem Valid.side_spec (h : Valid c d) (e : Endpoints n) :
    (side d.1 (edgeIndex e)).1 = edgeIndex (colors c e) ∧
    (side d.1 (edgeIndex e)).2 ≤ 6+14*Time.width n := by
  obtain ⟨p,u⟩ := h.root_spec e.1
  obtain ⟨q,v⟩ := h.root_spec e.2
  simp only [side,Cost.bind,edgeIndex,colors,ret,p,q]
  exact ⟨trivial,by omega⟩

theorem Valid.locate_spec (h : Valid c d) (e f : Endpoints n) :
    (locate d.1 (pairIndex (e,f))).1 = pairIndex (colors c e,colors c f) ∧
    (locate d.1 (pairIndex (e,f))).2 ≤ 14+28*Time.width n := by
  obtain ⟨p,u⟩ := h.side_spec e
  obtain ⟨q,v⟩ := h.side_spec f
  simp only [locate,Cost.bind,pairIndex,ret,p,q]
  exact ⟨trivial,by omega⟩

section Syntax

variable {F E X Y Z : Type} [Field F] [DecidableEq F]

theorem checkedGather {p : E → Run X} {q : E → Run Y}
    (a : Checked F (fun z => keep z (p z)))
    (b : Checked F (fun z : E × X => keep z (q z.1))) :
    Checked F (fun z => keep z (Cost.bind (p z) fun x =>
      Cost.bind (q z) fun y => ret (x,y))) :=
  .pipe a (.pipe b (.value .assoc))

theorem checkedSide {parents : E → Array ℕ} {e : E → Edge}
    (hp : View F parents) (he : View F e) :
    Checked F (fun z => keep z (side (parents z) (e z))) :=
  checkedGather (p := fun z => root (parents z) (e z).1)
    (q := fun z => root (parents z) (e z).2)
    (checkedRoot hp (.fst he))
    (checkedRoot (.comp (.fst .arg) hp) (.snd (.comp (.fst .arg) he)))

theorem checkedLocate {parents : E → Array ℕ} {p : E → Pair}
    (hp : View F parents) (he : View F p) :
    Checked F (fun z => keep z (locate (parents z) (p z))) :=
  checkedGather (p := fun z => side (parents z) (p z).1)
    (q := fun z => side (parents z) (p z).2)
    (checkedSide hp (.fst he))
    (checkedSide (.comp (.fst .arg) hp) (.snd (.comp (.fst .arg) he)))

theorem checkedStart {n : E → ℕ} (hn : View F n) :
    Checked F (fun z => keep z (start (n z))) := by
  have retId : ReadDigit F (fun _ : E => ret) := Expr.value .index (.snd .arg)
  have seq := checkedTabulate retId hn
  have unit := Checked.extend (F := F) (n := fun z : E × Array ℕ => n z.1)
    .index (.comp (.fst .arg) hn) (.lit .index 1)
  exact Checked.pipe seq (Checked.pipe unit (.value .assoc))

end Syntax
end GMP.Greedy
