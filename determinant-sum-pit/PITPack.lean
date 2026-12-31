import PITSearch

/-!
# Packing the direct sum in the elementary model

An address inside one variable combines a rank coordinate with a term
number. To avoid division or a table of arbitrary addresses, test all
triples (term, left position, right position). At most one summand survives.
Multiplication of an index by s is s additions.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.PIT
open Algorithm

variable {s d m n g : ℕ} {F : Type} [Field F]

abbrev Trip (s d : ℕ) := Fin s × Fin d × Fin d
abbrev Cores (s d n : ℕ) (F : Type) := Fin s → Data d n F

def slotNo (j : Fin s) (a : Fin d) := j.val + s * a.val

def emit (D : Cores s d n F) (e : Entry (d*s) n) (p : Trip s d) : F :=
  if e.1.2.val = slotNo p.1 p.2.1 then
    if e.2.2.val = slotNo p.1 p.2.2 then
      D p.1 ((e.1.1,p.2.1),e.2.1,p.2.2)
    else 0
  else 0

private lemma address_eq (i : Row d n) (a : Fin d) (j k : Fin s) :
    (layout d s n (i,j)).2.val = slotNo k a ↔ i.2 = a ∧ j = k := by
  change (finProdFinEquiv (i.2,j)).val = (finProdFinEquiv (a,k)).val ↔ _
  rw [← Fin.ext_iff,Equiv.apply_eq_iff_eq,Prod.mk.injEq]

theorem joint_eq (D : Cores s d n F) (e : Entry (d*s) n) :
    joint D e = ∑ p, emit D e p := by
  rcases e with ⟨l,r⟩
  obtain ⟨⟨i,j⟩,rfl⟩ := (layout d s n).surjective l
  obtain ⟨⟨k,t⟩,rfl⟩ := (layout d s n).surjective r
  change merge (fun l => square (D l)) (layout d s n (i,j)) (layout d s n (k,t)) = _
  simp only [merge,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Matrix.blockDiagonal_apply,emit,address_eq]
  rw [Finset.sum_eq_single (j,i.2,k.2)]
  · by_cases h : j = t
    · subst t
      simp only [and_self,if_true]
      rfl
    · simp [h,Ne.symm h]
  · rintro ⟨a,b,c⟩ _ ne
    split
    · rename_i h
      split
      · rename_i h'
        exact (ne (Prod.ext h.2.symm (Prod.ext h.1.symm h'.1.symm))).elim
      · rfl
    · rfl
  · simp

section Bounds
variable [Height F] {H : ℕ}

def BatchBound (H : ℕ) (p : Batch s m n F) : Prop :=
  ∀ j, ht (p j).1 ≤ H ∧ InputBound H (p j).2

def CoreBound (H : ℕ) (D : Cores s d n F) : Prop := ∀ j, VBound H (D j)

theorem ht_joint {D : Cores s d n F} (h : CoreBound H D) : VBound H (joint D) := by
  intro e
  simp only [joint,flatMat,merge,Matrix.submatrix_apply,Matrix.blockDiagonal_apply]
  split
  · exact h _ _
  · simp

theorem ht_emit {D : Cores s d n F} (h : CoreBound H D) (e : Entry (d*s) n)
    (p : Trip s d) : ht (emit D e p) ≤ H := by
  unfold emit
  split_ifs <;> first | exact h _ _ | simp

def emitCost (s : ℕ) :=
  let cmp := 6+(4+(s+1)*12+1)+1
  cmp+(cmp+29+1+1)+1+1

def joinCost (s d n H : ℕ) :=
  let w := n*(d*s)
  let b := (s*(d*d)+1)*(emitCost s+5+H+3)
  (w*w+1)*(b+7+2)

private abbrev EmitIn (s d n : ℕ) (F : Type) :=
  (Cores s d n F × Entry (d*s) n) × Trip s d

private def certCmp (P : EmitIn s d n F → Prop)
    {f : EmitIn s d n F → Fin d} {g : EmitIn s d n F → Fin (d*s)}
    (a : Cert F P f 4) (b : Cert F P g 5) :
    Cert F P (fun x => decide ((g x).val = slotNo x.2.1 (f x))) (6+(4+(s+1)*12+1)+1) := by
  let x := Cert.id (F := F) (P := P)
  let y := Cert.id (F := F) (P := fun q : EmitIn s d n F × Fin s => P q.1)
  let t (v : EmitIn s d n F) (_ : Fin s) := (f v).val
  have scale : Cert F P (fun v => s*(f v).val) ((s+1)*12) := by
    let term := y.fst.thenDo a.val (fun _ h => h)
    refine ((Cert.sumN (P := P) (f := t) term).congr ?_).weaken ?_
    · intro v _
      simp [t]
    · rw [Fintype.card_fin]
      exact le_rfl
  exact b.val.eqN (x.snd.fst.val.plus scale)

private def certEmit (P : EmitIn s d n F → Prop) :
    Cert F P (fun p => emit p.1.1 p.1.2 p.2) (emitCost s) := by
  let x := Cert.id (F := F) (P := P)
  let l := certCmp P x.snd.snd.fst x.fst.snd.fst.snd
  let r := certCmp P x.snd.snd.snd x.fst.snd.snd.snd
  let a := x.fst.snd.fst.fst.pair x.snd.snd.fst
  let b := x.fst.snd.snd.fst.pair x.snd.snd.snd
  let v := (x.fst.fst.read x.snd.fst).read (a.pair b)
  let inside := r.branch (v.restrict fun _ h => h.1) Cert.zero
  exact (l.branch (inside.restrict fun _ h => h.1) Cert.zero).congr (by
    intro p _
    simp [emit])

def certJoint (H : ℕ) :
    Cert F (CoreBound (F := F) (s := s) (d := d) (n := n) H) joint (joinCost s d n H) := by
  let P (x : Cores s d n F × Entry (d*s) n) := CoreBound H x.1
  let e := certEmit (fun q : EmitIn s d n F => P q.1)
  let a := Cert.sum (P := P) (f := fun q => emit q.1 q.2) e
    (fun q h p => ht_emit h q.2 p)
  exact (Cert.tab (P := CoreBound H) (f := joint)
    (a.congr (fun q _ => (joint_eq q.1 q.2).symm))).weaken (by
      simp only [Entry,Trip,Row,Fintype.card_prod,Fintype.card_fin]
      exact le_rfl)

end Bounds

theorem poly_joinCost {X : Type} {size N H : X → ℕ} (s d : ℕ)
    (hn : PBound size N) (hh : PBound size H) :
    PBound size (fun x => joinCost s d (N x) (H x)) := by
  let c := fun k => PBound.const (s := size) k
  have w := hn.mul (c (d*s))
  have b := (c (s*(d*d)+1)).mul (((c (emitCost s+5)).add hh).add (c 3))
  exact ((w.mul w).add (c 1)).mul ((b.add (c 7)).add (c 2))

end BoundedRank.PIT
