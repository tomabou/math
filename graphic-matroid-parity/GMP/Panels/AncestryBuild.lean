import GMP.Panels.AncestryData
import GMP.Panels.AncestryLinks

/-!
# Checked linear construction of the child and sibling chains
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

abbrev Chains := Array ℕ × Array ℕ
abbrev Building := (Input × ℕ) × Chains

def push (z : ℕ × Building) : Run Building :=
  let x := z.1
  let p := z.2
  Cost.bind (parentAt (p.1.1,x)) fun up =>
  Cost.bind (Cost.read p.2.1 up 0) fun head =>
  Cost.bind (edit ((p.1,p.2.2,x,head),p.2.1) up x) fun q =>
  mapBuilding (edit ((q.1.1,q.2),q.1.2.1) q.1.2.2.1 q.1.2.2.2)
where
  mapBuilding (w : Run (((Input × ℕ) × Array ℕ) × Array ℕ)) : Run Building :=
    ((w.1.1.1,w.1.1.2,w.1.2),w.2)

def insertAll (z : Building) : Run Building :=
  Cost.loop z.1.2 (fun i s => push (i,s)) z

def build (d : Input) : Run Building :=
  Cost.bind (Cost.mul 3 d.1) fun n =>
  Cost.bind (extend (d,n) n 0) fun u =>
  Cost.bind (extend u u.1.2 0) fun v =>
  insertAll (v.1.1,v.1.2,v.2)

variable {K : Type} [Field K] [DecidableEq K]

theorem push_checked : Checked K push := by
  unfold push push.mapBuilding
  certify_cost [parentAt_expr (F := K)]

theorem insertAll_checked : Checked K insertAll := by
  certify_cost [push_checked (K := K)]

theorem build_checked : Checked K build := by certify_cost [insertAll_checked (K := K)]

variable {d : Input} {F : Tree} {i j : ℕ} {c : Chains}

structure Linked (F : Tree) (i : ℕ) (c : Chains) : Prop where
  heads : c.1.size = F.size
  after : c.2.size = F.size
  head : ∀ j < F.size, c.1[j]? = some ((F.kidsTo j i).headD 0)
  next : ∀ j < i, c.2[j]? = some (F.sibling j)

def empty (n : ℕ) : Chains := (Array.replicate n 0,Array.replicate n 0)

theorem Linked.empty (F : Tree) : Linked F 0 (Ancestry.empty F.size) := by
  refine ⟨Array.size_replicate,Array.size_replicate,?_,by simp⟩
  intro j hj
  simp [Ancestry.empty,hj,Tree.kidsTo_zero]

def attach (F : Tree) (i : ℕ) (c : Chains) : Chains :=
  (c.1.setIfInBounds (F.parent i) i,c.2.setIfInBounds i (F.sibling i))

theorem Linked.push (ok : Fits d) (h : Linked ok.tree i c) (bound : i < ok.tree.size) :
    let z := Ancestry.push (i,(d,ok.tree.size),c)
    z.1 = ((d,ok.tree.size),attach ok.tree i c) ∧ z.2 ≤ 14 := by
  have e : c.1[parent d i]? = some (ok.tree.sibling i) := h.head _ (ok.tree.bounded i bound)
  simp only [Ancestry.push,Ancestry.push.mapBuilding,parentAt_eq,Cost.bind,Cost.read,edit,
    Cost.write,e,Option.getD_some,attach]
  refine ⟨rfl,?_⟩
  split <;> decide

theorem Linked.attach (h : Linked F i c) (bound : i < F.size) :
    Linked F (i+1) (Ancestry.attach F i c) := by
  refine ⟨Array.size_setIfInBounds.trans h.heads,Array.size_setIfInBounds.trans h.after,?_,?_⟩
  · intro j hj
    have b := F.bounded i bound
    simp only [Ancestry.attach,Array.getElem?_setIfInBounds,h.heads,b,h.head j hj,
      Tree.kidsTo_succ]
    by_cases hi : i = 0
    · subst i
      simp [Tree.kidsTo_zero]
    by_cases e : F.parent i = j <;> simp [e,show 0 < i by omega]
  · intro j hj
    simp only [Ancestry.attach,Array.getElem?_setIfInBounds,h.after,bound]
    by_cases e : i = j
    · subst j; simp
    · simpa [e] using h.next j (by omega)

def pushed (d : Input) (k : ℕ) :=
  Cost.loop k (fun j s => push (j,s)) ((d,3*d.1),empty (3*d.1))

theorem pushed_result (ok : Fits d) (bound : i ≤ ok.tree.size) :
    let z := pushed d i
    z.1.1 = (d,ok.tree.size) ∧ Linked ok.tree i z.1.2 ∧ z.2 ≤ 1+16*i := by
  induction i with
  | zero => exact ⟨rfl,Linked.empty ok.tree,le_rfl⟩
  | succ i ih =>
    obtain ⟨same,links,cost⟩ := ih (by omega)
    obtain ⟨step,pay⟩ := links.push ok bound
    have start : (pushed d i).1 = ((d,ok.tree.size),(pushed d i).1.2) := Prod.ext same rfl
    unfold pushed at *
    rw [loop_succ]
    dsimp only
    rw [start,step]
    exact ⟨rfl,links.attach bound,by omega⟩

theorem build_result (ok : Fits d) :
    let z := build d
    z.1.1 = (d,ok.tree.size) ∧ Linked ok.tree ok.tree.size z.1.2 ∧ z.2 ≤ 7+22*ok.tree.size := by
  obtain ⟨e,h,cost⟩ := pushed_result ok le_rfl
  refine ⟨e,h,?_⟩
  change 1 + ((1+3*ok.tree.size) + ((1+3*ok.tree.size) +
    (pushed d ok.tree.size).2 + 1) + 1) + 1 ≤ _
  omega

end GMP.Panels.Ancestry
