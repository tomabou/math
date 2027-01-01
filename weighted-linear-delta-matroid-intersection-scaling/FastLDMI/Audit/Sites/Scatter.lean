import FastLDMI.Audit.Sites.Stamped

/-!
A scattered normal is written only at the current addresses. We pass
an arbitrary old row through that loop. Equality of the actual scalar
cells at every address in the site, together with equality of the two
descriptor handles and time, is enough for the consumers below. In
particular there is no assumption about a cleared ambient vector.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Sparse
variable {old g : V → K} {p : Fin n → V} {l : List (Fin n)}

def writeNormal (old : V → K) (p : Fin n → V) (a : Fin n → K) :
    List (Fin n) → Measured (V → K)
  | [] => ⟨old,steps [.read,.jump,.write]⟩
  | i :: t =>
    let r := writeNormal old p a t
    ⟨Function.update r.result (p i) (a i),
      r.time+steps [.read,.jump,.read,.read,.read,.read,.jump,.read,.write,.write]⟩

theorem writeNormal_exact (old : V → K) (p : Fin n → V) (a : Fin n → K) (l : List (Fin n)) :
    let y := writeNormal old p a l
    let z := scatter p a l
    y.time = z.time ∧ ∀ v, y.result v = if v ∈ l.map p then z.result v else old v := by
  induction l with
  | nil => simp [writeNormal,scatter]
  | cons i l ih =>
    simp only [writeNormal,scatter,ih.1,true_and,List.map_cons,List.mem_cons]
    intro v
    by_cases h : v = p i
    · subst v; simp
    simp [h,ih.2]

def rawCard (z : Buffer V) (old : V → K) (p : Fin n → V)
    (R : FastLDMI.Scan.State (Fin n) K) (y : Fin n → K) (i : Fin n) : Measured (Card V K) :=
  let w := table n (fun j =>
    ⟨(if R.mode i = .pin then Star.unitVec K i else y) j,
      steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write]⟩)
  let t := table n (fun j =>
    ⟨decide (R.tag j = i),steps [.read,.read,.read,.jump,.write]⟩)
  let a := Sparse.select z p t.result
  let e := writeNormal old p w.result (List.finRange n)
  ⟨⟨a.result,p i,e.result⟩,w.time+t.time+a.time+e.time+steps [.read,.read,.jump,.read,
    .jump,.read,.jump,.read,.jump,.read,.write,.write,.write]⟩

def AgreeRows (l : List V) (f g : V → K) := ∀ i ∈ l, f i = g i

theorem rawCard_exact (z : Buffer V) (old : V → K) (p : Fin n → V)
    (R : FastLDMI.Scan.State (Fin n) K) (y : Fin n → K) (i : Fin n) :
    let q := rawCard z old p R y i
    let t := cardAt z p R y i
    q.time = t.time ∧ q.result.keys = t.result.keys ∧ q.result.pivot = t.result.pivot ∧
      AgreeRows q.result.keys.rows q.result.normal t.result.normal := by
  let w := table n (fun j =>
    Measured.mk ((if R.mode i = .pin then Star.unitVec K i else y) j)
      (steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.read,.write]))
  let t := table n (fun j =>
    Measured.mk (decide (R.tag j = i)) (steps [.read,.read,.read,.jump,.write]))
  have a := writeNormal_exact old p w.result (List.finRange n)
  refine ⟨?_,rfl,rfl,?_⟩
  · simp only [rawCard,cardAt,writeNormal_exact _ _ _ _ |>.1]
  intro v e
  have h : v ∈ (List.finRange n).map p := by
    change v ∈ (Sparse.select z p t.result).result.rows at e
    rw [(install_keys z p t.result).2.1] at e
    change v ∈ (Coordinates.collect p t.result (List.finRange n)).result at e
    rw [collect_result] at e
    obtain ⟨j,x,rfl⟩ := List.mem_map.mp e
    exact List.mem_map.mpr ⟨_,(List.mem_filter.mp x).1,rfl⟩
  exact (a.2 v).trans (if_pos h)

end FastLDMI.Audit.Sites
