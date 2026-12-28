import GMP.Near.Sample.Tape

/-!
# Ordering an arbitrary token tape before sampling

The transfer back to the input tape counts distinct physical positions,
even if their keys agree.
-/

namespace GMP.Near.Sample

open GMP.Cluster GMP.Cost GMP.Shell GMP.Reduction.ArrayCode

abbrev Job := (ℕ × ℕ) × Tape

def key (l : Tape) (i : ℕ) : Radix.Key := ((item l i).1,(item l i).2,0,0)

def rankKey (l : Tape) (i : ℕ) :=
  Cost.bind (Cost.read l i (0,0)) fun y =>
  ret (y.1,y.2,0,0)

def sizes (x : Job) :=
  Cost.bind (size x.2) fun n =>
  Cost.bind (Cost.add x.1.1 x.1.2) fun s =>
  Cost.bind (Cost.add s 1) fun B =>
  ret (n,B)

def pull (x : Tape × Array ℕ) (i : ℕ) :=
  Cost.bind (Cost.read x.2 i 0) fun j =>
  Cost.read x.1 j (0,0)

def permute (f : Token × Tape → Run (Array ℕ))
    (g : (ℕ × Tape) × Array ℕ → Run Tape) (x : Job) :=
  Cost.bind (sizes x) fun d =>
  Cost.bind (f (d,x.2)) fun b => g ((d.1,x.2),b)

def reorder := permute (fun z => Radix.sort z.1.1 z.1.2 (rankKey z.2))
  (fun z => fill (0,0) z.1.1 (pull (z.1.2,z.2)))

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem readsRank : Reads F rankKey := by unfold Reads; certify_cost

theorem readsPull : Reads F pull := by unfold Reads; certify_cost

theorem checkedPermute {f : Token × Tape → Run (Array ℕ)}
    {g : (ℕ × Tape) × Array ℕ → Run Tape}
    (hf : Checked F (fun x => keep x (f x))) (hg : Checked F (fun x => keep x (g x))) :
    Checked F (fun x => keep x (permute f g x)) := by
  have first : Move F (fun z : Job × Token => (z.1.1,z.2,z.1.2)) := by certify_cost
  have second : Move F (fun z : Token × (Token × Tape) × Array ℕ =>
      (z.1,(z.2.1.1.1,z.2.1.2),z.2.2)) := by certify_cost
  have out : Move F (fun z : Token × ((ℕ × Tape) × Array ℕ) × Tape =>
      ((z.1,z.2.1.1.2),z.2.2)) := by certify_cost
  unfold permute
  apply letKeep
  · certify_cost
  have done := Checked.output (.input second (.frame hg)) out
  exact .pipe (.input first (.frame hf)) done

theorem checkedReorder : Checked F (fun x => keep x (reorder x)) := by
  have sort := Radix.checkedSort (n := fun z : Token × Tape => z.1.1) (B := fun z => z.1.2)
    (.fst (.fst .arg)) (.snd (.fst .arg)) ((readsRank (F := F)).focus (.snd .arg))
  have get : View F (fun z : (ℕ × Tape) × Array ℕ => (z.1.2,z.2)) := by certify_cost
  have finish := checkedFill (n := fun z : (ℕ × Tape) × Array ℕ => z.1.1)
    (d := fun _ => (0,0)) (.fst (.fst .arg)) (by certify_cost) (readsPull.focus get)
  exact checkedPermute sort finish

end Syntax

def Reordered (l t : Tape) := l.size = t.size ∧ ∃ b,
  Radix.Permutation l.size b ∧ ∀ i < l.size, item t i = item l (load b i)

variable {R N G x r : ℕ} {l t : Tape} {P : ℕ → Prop}

theorem Reordered.few (h : Reordered l t) (few : Few t r P x) : Few l r P x := by
  obtain ⟨size,b,perm,eq⟩ := h
  intro S good
  have inj : Set.InjOn (Radix.position b) ↑S := by
    intro i hi j hj same
    rw [← perm.get_pos (good _ hi).1,same,perm.get_pos (good _ hj).1]
  rw [← Finset.card_image_of_injOn inj]
  apply few
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨lt,own,test⟩ := good j hj
  have valid := perm.pos_lt lt
  rw [eq _ valid,perm.get_pos lt]
  exact ⟨valid.trans_eq size,own,test⟩

theorem permute_spec {f : Token × Tape → Run (Array ℕ)}
    {g : (ℕ × Tape) × Array ℕ → Run Tape}
    (h : Fits R N l)
    (hf : let z := f ((l.size,R+N+1),l)
      Radix.Sorted l.size (key l) z.1 ∧ z.2 ≤ 67+44*(R+N+1)+l.size*(8*2+119))
    (hg : ∀ b, let z := g ((l.size,l),b)
      z.1.size = l.size ∧ (∀ i < l.size, z.1[i]? = some (pull (l,b) i).1) ∧
        z.2 ≤ 3+l.size*(3+7)) :
    let y := permute f g ((R,N),l)
    Reordered l y.1 ∧ Ordered R N y.1 ∧ y.2 ≤ 122+44*(R+N)+145*l.size := by
  let b := (f ((l.size,R+N+1),l)).1
  let t := (g ((l.size,l),b)).1
  obtain ⟨sorted,cost⟩ := hf
  obtain ⟨size,get,c⟩ := hg b
  have val (i) (hi : i < l.size) : item t i = item l (load b i) := by
    unfold t item
    rw [get i hi]
    rfl
  have dims : sizes ((R,N),l) = ((l.size,R+N+1),6) := rfl
  have ready : Ordered R N t := by
    constructor
    · intro i hi
      have lt := hi.trans_eq size
      rw [val _ lt]
      exact h _ (sorted.valid _ lt)
    intro i j le hj
    have lt := hj.trans_eq size
    rw [val _ (le.trans_lt lt),val _ lt]
    have cmp := sorted.order _ _ le lt
    simp only [Radix.Before,key] at cmp
    unfold Step b
    omega
  have out : Reordered l t := ⟨size.symm,b,sorted.toPermutation,val⟩
  simp only [permute,Cost.bind,dims]
  exact ⟨out,ready,by unfold b at c; omega⟩

theorem reorder_spec (h : Fits R N l) :
    let y := reorder ((R,N),l)
    Reordered l y.1 ∧ Ordered R N y.1 ∧ y.2 ≤ 122+44*(R+N)+145*l.size := by
  have bound (i : ℕ) (hi : i < l.size) : Radix.Fits (R+N+1) (key l i) := by
    obtain ⟨r,lo,up⟩ := h i hi
    simp only [Radix.Fits,key]
    omega
  exact permute_spec (f := fun z => Radix.sort z.1.1 z.1.2 (rankKey z.2))
    (g := fun z => fill (0,0) z.1.1 (pull (z.1.2,z.2))) h
    (Radix.sort_spec (f := rankKey l) (c := 2) bound (fun _ _ => ⟨rfl,le_rfl⟩))
    (fun b => fill_spec (n := l.size) (g := pull (l,b)) (c := 3) (0,0) (fun _ _ => le_rfl))

end GMP.Near.Sample
