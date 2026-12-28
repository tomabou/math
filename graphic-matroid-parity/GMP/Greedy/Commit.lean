import GMP.Greedy.Plan

/-!
# Committing both links and proving the independent-pair test

The second direction is selected only after the first link updates
the sizes. In the proof, two applications of the single-column span
criterion cover all inputs, including adjacent and parallel edges.
-/

namespace GMP.Greedy

open GMP.Cost GMP.Reduction.ArrayCode Finset

def joinSecond (d : Cells) (f : Edge) :=
  Cost.bind (choose d.2 f) fun q => attach d q.1 q.2

def commit (d : Cells) (p : Pair) :=
  Cost.bind (attach d p.1.1 p.1.2) fun d' => joinSecond d' p.2

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedAttach :
    Checked F (fun z : Edge × Cells => attach z.2 z.1.1 z.1.2) := by
  unfold attach
  apply letChecked
  · exact .read .index (.snd (.snd .arg)) (.fst (.fst .arg)) (.lit .index 0)
  apply letChecked
  · exact .read .index (.snd (.snd (.fst .arg))) (.snd (.fst (.fst .arg))) (.lit .index 0)
  apply letChecked
  · exact .idx .add (.snd (.fst .arg)) (.snd .arg)
  have m : Move F (fun z : (((Edge × Cells) × ℕ) × ℕ) × ℕ => z.1.1.1) := by
    certify_cost
  have a : View F (fun z : (((Edge × Cells) × ℕ) × ℕ) × ℕ => z.1.1.1.1.1) := by
    certify_cost
  have b : View F (fun z : (((Edge × Cells) × ℕ) × ℕ) × ℕ => z.1.1.1.1.2) := by
    certify_cost
  exact Checked.output (dualWrite m a b b (.snd .arg)) .snd

theorem checkedSecond :
    Checked F (fun z : Edge × Cells => joinSecond z.2 z.1) := by
  unfold joinSecond
  apply letChecked
  · exact .input (.pair (.snd (.snd .arg)) (.fst .arg)) exprChoose
  exact .input (.comp (.split .snd .arg) .swap) checkedAttach

theorem checkedCommit :
    Checked F (fun z : Pair × Cells => commit z.2 z.1) := by
  have m : Move F (fun z : Pair × Cells => (z.1.2,z.1.1,z.2)) :=
    .comp .assoc swapFirst
  exact Checked.input m (Checked.pipe (.frame checkedAttach) checkedSecond)

end Syntax

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)}
variable {d : Cells} {c : Color n} {J : Finset (Fin m)} {p : Fin m}

def both (d : Cells) (c : Color n) (e f : Endpoints n) : Color n :=
  joined (linked d c e) (joined d c e) f

theorem commit_eq (d : Cells) (c : Color n) (e f : Endpoints n) :
    commit d (proposed d c e f) = (linked (linked d c e) (joined d c e) f,28) := by
  let a := arrow d c e
  have first : attach d a.1.val a.2.val = (linked d c e,10) := rfl
  change Cost.bind (attach d a.1.val a.2.val) (fun d' =>
    joinSecond d' (edgeIndex (colors (joined d c e) f))) = _
  rw [first]
  simp only [Cost.bind,joinSecond,choose_eq]
  rfl

theorem positions_insert (J : Finset (Fin m)) (p : Fin m) :
    Instance.positions (insert p J) =
      insert (p,true) (insert (p,false) (Instance.positions J)) := by
  ext ⟨q,b⟩
  cases b <;> simp

/-- The invariant of a selection before a trial. -/
structure State (G : Instance (Fin n) (Fin m)) (J : Finset (Fin m)) (c : Color n)
    (d : Cells) : Prop where
  feasible : G.Feasible J
  colors : Components G (Instance.positions J) c
  valid : Valid c d

def trial (G : Instance (Fin n) (Fin m)) (d : Cells) (c : Color n) (p : Fin m) :=
  proposed d c (G.edge (p,false)) (G.edge (p,true))

theorem State.accepts (h : State G J c d) (fresh : p ∉ J) :
    (passes (trial G d c p)).1 = true ↔ G.Feasible (insert p J) := by
  have first : (p,false) ∉ Instance.positions J := by simpa
  have second : (p,true) ∉ insert (p,false) (Instance.positions J) := by simpa
  have next := h.colors.after (e := (p,false)) (direction d c _)
  rw [trial,passes_iff,Instance.Feasible,positions_insert,next.insert_iff second,
    h.colors.insert_iff first, and_iff_right (show G.Forest (Instance.positions J) from h.feasible)]
  rfl

theorem State.after (h : State G J c d) (fresh : p ∉ J)
    (ok : (passes (trial G d c p)).1 = true) :
    State G (insert p J) (both d c (G.edge (p,false)) (G.edge (p,true)))
      (commit d (trial G d c p)).1 := by
  have feasible := (h.accepts fresh).mp ok
  rw [trial,passes_iff] at ok
  rw [trial,commit_eq]
  let e := G.edge (p,false)
  let f := G.edge (p,true)
  refine ⟨feasible,?_,(h.valid.linked e ok.1).linked f ok.2⟩
  rw [positions_insert]
  exact (h.colors.after (e := (p,false)) (direction d c e)).after
    (direction (linked d c e) (joined d c e) f)

end GMP.Greedy
