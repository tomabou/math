import FastLDMI.Emission.Masks

/-! Register operands are presented from left to right. Each argument takes one load and one store. A dispatch and a return surround each fixed call. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}

universe u v

structure Arguments (A : Type u) where
  value : A
  events : List Steps.Event

def slot {A : Type u} (x : A) : Arguments A := ⟨x,[.load,.store]⟩

def pass {A : Type u} {B : Type v} (x : A) (t : Arguments B) : Arguments (A × B) :=
  ⟨(x,t.value),.load::.store::t.events⟩

def enter {A : Type u} (x : Arguments A) := (x.events ++ [Steps.Event.jump]).length

def back := ([.jump] : List Steps.Event).length

def retire := ([.store] : List Steps.Event).length

theorem enter_slot {A : Type u} (x : A) : enter (slot x) = 3 := rfl

theorem enter_pass {A : Type u} {B : Type v} (x : A) (t : Arguments B) :
    enter (pass x t) = enter t + 2 := rfl

end
end FastLDMI.Emission

/-! Root.issue, Root.send and the two-mask worker take five, seven and four register arguments. The emitter obtains the stored inverse column directly. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]
variable [Field K] [DecidableEq K]
variable [Fintype T] [Fintype I]

def project (q : DTree.Processor K) (a : Axis T) (r : Axis (Axes T I))
    (want : Bool) (U : Finset T) (u : Store (Axes T I) K)
    (X : Traverse.State (Axes T I) K) (J : Tier.Stream.Jobs (Axes T I) K k)
    (B : Matrix (Axes T I) (Axes T I) K) (c : Column T I m) :
    MM.Result (Finset T × Finset (Fin m)) :=
  let f := pass a (pass r (pass want (pass U (slot u))))
  let x := let (a,r,w,U,u) := f.value; Root.issue a r w U u
  let g := pass (@q) (pass (Index.ofAxis r) (pass u
    (pass x.value (pass X (pass B (slot J))))))
  let y := let (p,v,u,x,X,B,J) := g.value; Root.send p v u x X B J
  let h := pass a (pass c (pass x.value (slot y.value)))
  let z := let (a,c,x,D) := h.value; viewRoot (root a c x D)
  ⟨z.value,enter f+x.cost+back+(enter g+y.cost+back)+(enter h+z.cost+back)+retire⟩

theorem project_time (x y z : ℕ) :
    11+x+1+(15+y+1)+(9+z+1)+1 = x+y+z+39 := by omega

theorem project_eq (q : DTree.Processor K) (a : Axis T) (r : Axis (Axes T I))
    (want : Bool) (U : Finset T) (u : Store (Axes T I) K)
    (X : Traverse.State (Axes T I) K) (j : Tier.Stream.Report (Axes T I) K r.len)
    (B : Matrix (Axes T I) (Axes T I) K) :
    project q a r want U u X j.events B j.axis.symm = Root.project q a r want U u X j B := by
  simp only [project,Root.project,pass,slot,root_eq]
  congr 1
  exact project_time _ _ _

end
end FastLDMI.Emission

/-! The child interface for exchange is fixed. Store just the six handles or scalars on which that interface depends. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}

structure Payload (V K : Type) (k : ℕ) where
  bank : MM.Kernels
  state : Traverse.State V K
  matrix : Matrix V V K
  marks : V → ℕ
  jobs : Tier.Stream.Jobs V K k
  cursor : ℕ
  bound : cursor ≤ k

def save (G : MM.Kernels) (X : Traverse.State V K) (B : Matrix V V K)
    (φ : V → ℕ) (J : Tier.Stream.Jobs V K k) : Evaluation (Payload V K k) :=
  ⟨⟨G,X,B,φ,J,k,le_rfl⟩,[.allocate,.store,.store,.store,.store,.store,.store]⟩

def request [DecidableEq V] [Field K] [DecidableEq K] (s : Payload V K k) :
    DTree.Inquiry V K :=
  DTree.answer (DTree.sparse K s.bank) s.state s.matrix s.marks s.jobs s.cursor s.bound

theorem request_eq [DecidableEq V] [Field K] [DecidableEq K]
    (G : MM.Kernels) (X : Traverse.State V K) (B : Matrix V V K)
    (φ : V → ℕ) (J : Tier.Stream.Jobs V K k) :
    @request _ _ _ _ _ _ (save G X B φ J).value =
      @DTree.answer _ _ _ _ _ _ (DTree.sparse K G) X B φ J k le_rfl := rfl

end
end FastLDMI.Emission

/-! The exchange keeps the marks, registry, dense cache, selected-index list and child algorithm of the original. Its final worker uses only the inverse column. -/

namespace FastLDMI.Emission
open LDMI DTree Arbor Tier Steps
open scoped Matrix
noncomputable section

variable {V T I K : Type} {m k : ℕ}
variable [DecidableEq T] [DecidableEq I]
variable [Field K] [DecidableEq K]
variable [Fintype T] [Fintype I]

set_option synthInstance.maxSize 1000

def exchange (G : MM.Kernels) (a : Axis T) (v : Index (Axes T I)) (h : Axes T I)
    (x : Store (Axes T I) K) (t : Finset T) (sel : Finset (Axes T I))
    (c : Column T I m) (X : Traverse.State (Axes T I) K)
    (Z : Matrix (Axes T I) (Axes T I) K) (J : Tier.Stream.Jobs (Axes T I) K k) :
    MM.Result (Finset (Fin m)) :=
  let A := pass v (slot J)
  let φ := DTree.marks A.value.1 A.value.2
  let B := pass v (pass x.m (pass (id : Axes T I → Axes T I)
    (pass φ.value (slot k))))
  let u := DTree.Registry.build B.value.1 B.value.2.1 B.value.2.2.1
    B.value.2.2.2.1 B.value.2.2.2.2
  let s := save G X Z φ.value J
  let C := pass v (slot x)
  let d := Root.cache C.value.1 C.value.2
  let D := pass a (slot t)
  let j := Maximum.list D.value.1 D.value.2
  let E := pass j.value (pass u.value (pass v (pass G (pass h
    (pass t (pass sel (pass d.value (slot s.value))))))))
  let y :=
    let u := E.value.2.1
    let e := E.value.2.2
    let f := e.2.2.2
    Maximum.capture E.value.1 u e.1 e.2.1 e.2.2.1 (Maximum.atTerminal I f.1)
      f.2.1 f.2.2.1 (DTree.subcalls (request f.2.2.2) id u)
  let F := pass c (pass t (slot y.value))
  let z := viewMaximum (maximum F.value.1 F.value.2.1 F.value.2.2)
  ⟨z.value,enter A+φ.cost+back+(enter B+u.cost+back)+s.events.length+
    (enter C+d.cost+back)+(enter D+j.cost+back)+(enter E+y.cost+back)+
    (enter F+z.cost+back)+retire⟩

theorem exchange_time (a b c d e f : ℕ) :
    5+a+1+(11+b+1)+7+(5+c+1)+(5+d+1)+(19+e+1)+(7+f+1)+1 =
      a+b+c+d+e+f+66 := by omega

theorem exchange_result {A : Type} (o : A) (a b c d e f : ℕ) :
    MM.Result.mk o (5+a+1+(11+b+1)+7+(5+c+1)+(5+d+1)+(19+e+1)+(7+f+1)+1) =
      MM.Result.mk o (a+b+c+d+e+f+66) :=
  congrArg (MM.Result.mk o) (exchange_time ..)

theorem exchange_eq (G : MM.Kernels) (a : Axis T) (v : Index (Axes T I)) (h : Axes T I)
    (x : Store (Axes T I) K) (t : Finset T) (sel : Finset (Axes T I))
    (σ : Axes T I ≃ Fin m) (X : Traverse.State (Axes T I) K)
    (Z : Matrix (Axes T I) (Axes T I) K) (J : Tier.Stream.Jobs (Axes T I) K k) :
    exchange G a v h x t sel σ.symm X Z J =
      Maximum.exchange G a v h x t sel σ X Z J := by
  simp only [exchange,Maximum.exchange,pass,slot,maximum_eq,request_eq]
  exact exchange_result _ _ _ _ _ _ _

end
end FastLDMI.Emission
