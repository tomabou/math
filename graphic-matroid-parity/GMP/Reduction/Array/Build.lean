import GMP.Reduction.Array.CheckNumber

/-!
# Writing the reduced graph

Each output slot reads a forward label ID, the corresponding original
endpoint and its inverse vertex ID. The original label table is moved
into the output and later used to lift the solution.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

abbrev Packed := Array ℕ × Input

def renameVertex (source ids rank : Array ℕ) (i : ℕ) : Run ℕ :=
  Cost.bind (Cost.div i 4) fun p =>
  Cost.bind (Cost.read ids p 0) fun old =>
  Cost.bind (Cost.mul 4 old) fun base =>
  Cost.bind (Cost.mod i 4) fun j =>
  Cost.bind (Cost.add base j) fun pos =>
  Cost.bind (Cost.read source pos 0) fun v =>
  Cost.read rank v 0

def writeGraph (x : Input) (d : Tables) : Run Packed :=
  Cost.bind (Cost.mul 4 d.1.1) fun slots =>
  Cost.bind (tabulate slots (renameVertex x.2 d.1.2.1 d.2.2.2)) fun a =>
  ret (d.1.2.1,d.2.1,a)

def compress (x : Input) := Cost.bind (layout x) (writeGraph x)

section Syntax

variable {F E X Y : Type} [Field F] [DecidableEq F]

theorem exprRename :
    ReadDigit F (fun z : Array ℕ × Cells => renameVertex z.1 z.2.1 z.2.2) := by
  unfold ReadDigit renameVertex
  apply letExpr
  · exact .idx .div (.snd .arg) (.lit .index 4)
  apply letExpr
  · exact .read .index (.fst (.snd (.fst (.fst .arg)))) (.snd .arg) (.lit .index 0)
  apply letExpr
  · exact .idx .mul (.lit .index 4) (.snd .arg)
  apply letExpr
  · exact .idx .mod (.snd (.fst (.fst (.fst .arg)))) (.lit .index 4)
  apply letExpr
  · exact .idx .add (.snd (.fst .arg)) (.snd .arg)
  apply letExpr
  · exact .read .index (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))
      (.snd .arg) (.lit .index 0)
  exact .read .index (.snd (.snd (.fst (.fst (.fst (.fst (.fst (.fst (.fst .arg)))))))))
    (.snd .arg) (.lit .index 0)

theorem checkedGraph :
    Checked F (fun z : Input × Tables => writeGraph z.1 z.2) := by
  unfold writeGraph
  apply letChecked
  · exact .idx .mul (.lit .index 4) (.fst (.fst (.snd .arg)))
  have src : View F (fun z : (Input × Tables) × ℕ =>
      (z.1.1.2,z.1.2.1.2.1,z.1.2.2.2.2)) :=
    .pair (.snd (.fst (.fst .arg))) (.pair
      (.fst (.snd (.fst (.snd (.fst .arg))))) (.snd (.snd (.snd (.snd (.fst .arg))))))
  have t := checkedTabulate (n := fun z : (Input × Tables) × ℕ => z.2)
    (exprRename.focus src) (.snd .arg)
  have out : Move F (fun z : ((Input × Tables) × ℕ) × Array ℕ =>
      (z.1.1.2.1.2.1,z.1.1.2.2.1,z.2)) :=
    .comp (.split (.comp (.comp .fst .snd)
      (.split (.comp .snd .fst) .fst)) .arg) .assoc
  exact Checked.pipe t (.value out)

theorem feed {p : E → Run X} {q : E → X → Run Y}
    (hp : Checked F (fun x => keep x (p x)))
    (hq : Checked F (fun z : E × X => q z.1 z.2)) :
    Checked F (fun x => Cost.bind (p x) (q x)) :=
  Checked.pipe hp hq

theorem checkedCompress : Checked F compress :=
  feed (p := layout) (q := writeGraph) checkedLayout checkedGraph

end Syntax

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem Indexed.inverse {S : Finset (Fin n)} {t : Numbers}
    (h : Indexed S t) (i : Fin S.card) :
    load t.2.2 (S.orderEmbOfFin rfl i).val = i.val := by
  have hv := h.rank (S.orderIsoOfFin rfl i)
  rw [OrderIso.symm_apply_apply] at hv
  exact hv

theorem rename_eq {d : Tables} (hl : Indexed G.retained d.1)
    (hv : Indexed G.active d.2) (p : Fin G.retained.card) {j : ℕ} (hj : j < 4) :
    (renameVertex (encode G).2 d.1.2.1 d.2.2.2 (4*p.val+j)).1 =
      atSlot (raw G.pack.reduced p) j := by
  have name : load d.1.2.1 p.val = (G.pack.label p).val := hl.original p
  have inv (i) : load d.2.2.2 (G.pack.vertex i).val = i.val := hv.inverse i
  change load d.2.2.2 (load (encode G).2
    (4 * load d.1.2.1 ((4*p.val+j)/4) + (4*p.val+j)%4)) = _
  rw [show (4*p.val+j)/4 = p.val by omega,show (4*p.val+j)%4 = j by omega,
    name,encode_at G _ hj]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  unfold raw
  rw [G.pack.edge (p,false),G.pack.edge (p,true)]
  rcases cases with rfl|rfl|rfl|rfl <;> exact inv _

theorem reduced_array {d : Tables} (hl : Indexed G.retained d.1)
    (hv : Indexed G.active d.2) :
    let z := tabulate (4*d.1.1) (renameVertex (encode G).2 d.1.2.1 d.2.2.2)
    z.1 = (encode G.pack.reduced).2 ∧ z.2 ≤ 3+80*G.retained.card := by
  rw [hl.card]
  obtain ⟨sz,entry,cost⟩ := tabulate_spec (4*G.retained.card)
    (renameVertex (encode G).2 d.1.2.1 d.2.2.2) (c := 13) (fun _ _ => le_rfl)
  refine ⟨ext (sz.trans (encode_size _).symm) ?_,by omega⟩
  intro i hi
  rw [sz] at hi
  let p : Fin G.retained.card := ⟨i/4,by omega⟩
  have hj : i%4 < 4 := by omega
  rw [entry i hi,← show 4*p.val+i%4 = i by dsimp [p]; omega,
    rename_eq G hl hv p hj,encode_at _ p hj]

structure Compressed (z : Packed) : Prop where
  graph : z.2 = encode G.pack.reduced
  size : z.1.size = m
  label : ∀ p, load z.1 p.val = (G.pack.label p).val

theorem writeGraph_spec {d : Tables} (hl : Indexed G.retained d.1)
    (hv : Indexed G.active d.2) :
    Compressed G (writeGraph (encode G) d).1 ∧
    (writeGraph (encode G) d).2 ≤ 6+80*G.retained.card := by
  obtain ⟨eq,c⟩ := reduced_array G hl hv
  simp only [writeGraph,Cost.bind,Cost.mul,ret]
  exact ⟨⟨Prod.ext hv.card eq,hl.space,hl.original⟩,by omega⟩

/-- All four passes, masks, ID tables and endpoint rewrites, including the
empty graph. The cost is for the same checked execution as the result. -/
theorem compress_spec :
    Compressed G (compress (encode G)).1 ∧
    (compress (encode G)).2 ≤ 106 + 65*n + 605*m := by
  obtain ⟨hl,hv,w⟩ := layout_spec G
  obtain ⟨good,cost⟩ := writeGraph_spec G hl hv
  exact bind_bound _ _ _ w good cost (by have := G.retained_le; omega)

end GMP.Reduction.ArrayCode
