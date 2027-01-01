import FastLDMI.Arms.Finish.Arrays
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Rank-two corrections on a pending pivot batch

The patch stack stores two explicit columns and one inverse per pivot.
There is no implicit evaluation of matrix products. Reading a single
matrix entry scans the current stack once.
-/

structure Patch (V K : Type) where
  first : V → K
  second : V → K
  scale : K

structure Pack (V K : Type) where
  base : LDMI.Mat V K
  mask : Finset V
  patches : List (Patch V K)
  count : ℕ

variable {P Q : Pack V K}


def entry (A : LDMI.Mat V K) (i j : V) : List (Patch V K) → Result K
  | [] => ⟨A i j,steps [.read,.jump,.read,.read,.read,.write]⟩
  | p :: l =>
    let e := entry A i j l
    ⟨e.value+(p.second i*p.first j-p.first i*p.second j)*p.scale,
      e.cost+steps [.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
        .mul,.read,.read,.read,.read,.read,.read,.mul,.add,.read,.mul,.read,.add,.write]⟩

omit [Fintype V] [DecidableEq V] [DecidableEq K] in
theorem entry_cost (A : LDMI.Mat V K) (i j : V) (L : List (Patch V K)) :
    (entry A i j L).cost = 6+26*L.length := by
  induction L <;> simp [entry,steps, *]
  omega

namespace Pack

/-- Mathematical denotation of the pending stack. -/
def current (P : Pack V K) : LDMI.Mat V K :=
  fun i j => (entry P.base i j P.patches).value

def plain (A : LDMI.Mat V K) : Pack V K := ⟨A,∅,[],0⟩

def start (d : Axis V) (A : LDMI.Mat V K) : Result (Pack V K) :=
  let q := blank d
  ⟨⟨A,q.value,[],0⟩,q.cost+steps [.read,.jump,.read,.write,.write,.write,.write]⟩

omit [Field K] [DecidableEq K] in
theorem start_ok (d : Axis V) (A : LDMI.Mat V K) :
    (start d A).value = plain A ∧ (start d A).cost ≤ 18+8*d.len := by
  obtain ⟨e,t⟩ := blank_spec d
  simp only [start,plain,e,steps,List.length_cons,List.length_nil]
  exact ⟨trivial,by omega⟩

def coordinate (P : Pack V K) (x i : V) : Result K :=
  let q := entry P.base i x P.patches
  ⟨q.value + (if i = x then 1 else 0),
    q.cost+steps [.read,.read,.read,.jump,.read,.read,.jump,.read,.add,.write]⟩

def gather (d : Axis V) (P : Pack V K) (x : V) :=
  Emit.fill d 0 (P.coordinate x)

omit [Fintype V] [DecidableEq K] in
theorem gather_ok (d : Axis V) (P : Pack V K) (x : V) :
    (gather d P x).value = LDMI.col P.current x ∧
    (gather d P x).cost ≤ 8+(23+26*P.patches.length)*d.len := by
  have p := Emit.fill_spec d 0 (P.coordinate x) (LDMI.col P.current x) (fun _ => rfl)
    (n := 16+26*P.patches.length) (by
      intro i;simp only [coordinate,entry_cost,steps,List.length_cons,List.length_nil];omega)
  refine ⟨p.1,?_⟩
  rw [gather]
  exact p.2.trans (by apply le_of_eq;ring)

def push (d : Axis V) (P : Pack V K) (x y : V) : Result (Pack V K) :=
  let f := P.gather d x
  let t := P.gather d y
  let s := entry P.base x y P.patches
  let patch : Patch V K := ⟨f.value,t.value,s.value⁻¹⟩
  ⟨⟨P.base,insert x (insert y P.mask),patch :: P.patches,P.count+1⟩,
    f.cost+t.cost+s.cost+steps [.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
      .read,.read,.read,.jump,.read,.mul,.write,.write,.write,.read,.read,.write,.write,
      .read,.read,.write,.write,.read,.add,.write,.write,.write,.write]⟩

omit [Fintype V] [DecidableEq K] in
theorem current_push (d : Axis V) (P : Pack V K) (x y : V) :
    (P.push d x y).value.current = LDMI.pivot P.current x y := by
  simp only [push,(gather_ok d P x).1,(gather_ok d P y).1]
  rfl

omit [Fintype V] [DecidableEq K] in
theorem push_cost (d : Axis V) (P : Pack V K) (x y : V) (p : P.patches.length < b) :
    (P.push d x y).cost ≤ 200*(d.len+1)*b := by
  have f := (gather_ok d P x).2
  have t := (gather_ok d P y).2
  simp only [push,entry_cost,steps,List.length_cons,List.length_nil]
  nlinarith [Nat.mul_le_mul_left d.len p.le]

end Pack

end
end FastLDMI.Arms.Finish
