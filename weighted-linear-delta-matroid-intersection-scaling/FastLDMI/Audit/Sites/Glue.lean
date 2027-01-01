import FastLDMI.Audit.Sites.Descriptor
import FastLDMI.Arms.DNS.Procedure

/-!
The one-pair leaf writes the coefficient of each local address. `none`
is an arbitrary untouched slot. The default convention for a sparse
column is used only outside the zone. `splice` is the same pair of list
copies as `finishList`, this time on concrete descriptors.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.DNS

def paint (K : Type) [Field K] (v : V) : List V → Measured (V → Option K)
  | [] => ⟨fun _ => none,steps [.read,.jump,.write]⟩
  | i::l =>
    let t := paint K v l
    ⟨Function.update t.result i (some (if i = v then 1 else 0)),
      t.time+steps [.read,.jump,.read,.read,.jump,.write,.add,.write]⟩

theorem paint_time (K : Type) [Field K] (v : V) (l : List V) :
    (paint K v l).time = 3+8*l.length := by
  induction l <;> simp [paint,steps, *]
  omega

theorem paint_at (K : Type) [Field K] (v : V) (l : List V) (i : V) :
    (paint K v l).result i = if i ∈ l then some (Star.unitVec K v i) else none := by
  induction l with
  | nil => simp [paint]
  | cons x l ih =>
    by_cases y : i = x
    · subst x
      by_cases b : i = v
      · subst i; simp [paint,Star.unitVec]
      simp [paint,b,Star.unitVec]
    simp [paint,ih,y]

def writeLeaf (K : Type) [Field K] (v : V) (l : List V) : Measured (Label V K) :=
  let p := l.headD v
  let t := paint K p l
  ⟨⟨l,p,fun i => (t.result i).getD (Star.unitVec K p i)⟩,
    t.time + steps [.read,.read,.jump,.read,.read,.jump,.write,.write,.write]⟩

theorem writeLeaf_result (K : Type) [Field K] (v : V) (l : List V) :
    (writeLeaf K v l).result = ⟨l,l.headD v, Star.unitVec K (l.headD v)⟩ := by
  unfold writeLeaf
  dsimp only
  congr 1
  funext i
  rw [paint_at]
  split <;> rfl

theorem writeLeaf_time (K : Type) [Field K] (v : V) (l : List V) :
    (writeLeaf K v l).time = leafFee l.length := by
  simp only [writeLeaf,paint_time,leafFee,steps,List.length_cons,List.length_nil]
  omega

def splice (P L R : List (Label V K)) :=
  let a := paste R L
  let b := paste a.result P
  (⟨b.result,a.time+b.time+steps [.read,.jump,.read,.jump,.write]⟩ :
    Measured (List (Label V K)))

omit [DecidableEq V] [Field K] in
theorem splice_result (P L R : List (Label V K)) :
    (splice P L R).result = P ++ L ++ R := by
  simp [splice,paste_result]

omit [Field K] in
theorem splice_exact (P L R : List (Label V K)) :
    project (splice P L R).result = (finishList (project P) (project L) (project R)).result ∧
    (splice P L R).time = (finishList (project P) (project L) (project R)).time := by
  simp [project,splice,finishList,paste_result,paste_time]

omit [Field K] in
theorem splice_named {P L R : List (Label V K)}
    (p : Named d P) (q : Named d L) (v : Named d R) : Named d (splice P L R).result := by
  rw [splice_result,Named.append,Named.append]
  exact ⟨⟨p,q⟩,v⟩

end FastLDMI.Audit.Sites
