import GMP.Near.Reps.Progress

/-!
# Fixed scalar procedures for a single update
-/

namespace GMP.Near.Reps

open GMP.Cost GMP.Near.Cell GMP.Near.Fixed GMP.Near.Micro GMP.Queries.Digit

def pigment (x : Palette × ℕ) :=
  let a := 2*x.2
  Geo.read (x.1.2,a)

def pigmentFormula : Formula Bit pigment := by fixed_formula [Geo.readFormula]

def add (z : Palette × Picks × ℕ) : Picks :=
  let q := z.2.1
  let j := z.2.2
  let a := j-1
  let b := q.1-1
  if j = 0 then q else if q.1 = 0 then (j,q.2)
  else if pigment (z.1,a) = pigment (z.1,b) then q else (q.1,j)

def addFormula : Formula Bit add := by fixed_formula [pigmentFormula]

def merge (z : Palette × Picks × Picks) : Picks :=
  let a := add (z.1,z.2.1,z.2.2.1)
  add (z.1,a,z.2.2.2)

def mergeFormula : Formula Bit merge := by fixed_formula [addFormula]

def lookup (x : Shape × Node × Sparse) :=
  let i := key x.1 x.2.1
  slots x.2.2 i

def lookupFormula : Formula Bit lookup := by fixed_formula [Geo.readFormula]

abbrev Info := Shape × ℕ × Node × Palette × Sparse

def rebuild (x : Info) : ℕ × Frame :=
  let v := x.1
  let i := x.2.1
  let u := x.2.2.1
  let p := x.2.2.2.1
  let t := x.2.2.2.2
  let a := number v u.1
  (a*axisSize v+address v u.2,
    if u.2.1 = 0 then
      (a,if pigment (p,i) = 0 then (0,0) else (i+1,0),(0,0),(0,0))
    else
      let l := left u
      let r := right u
      let x := lookup (v,l,t)
      let y := lookup (v,r,t)
      (a,merge (p,x,y),x,y))

def rebuildFormula : Formula Bit rebuild := by
  fixed_formula [lookupFormula,pigmentFormula,mergeFormula]

theorem rebuild_eq (d : Chart) (p : Palette) (t : Sparse) (i : ℕ) (u : Node) :
    rebuild (d.1,i,u,p,t) = (key d.1 u,recompute d p t i u) := rfl

end GMP.Near.Reps

namespace GMP.Near.Reps

open GMP.Cost GMP.Near.Cell GMP.Near.Fixed GMP.Near.Micro GMP.Queries.Digit
open GMP.Reduction.ArrayCode

namespace Stage

abbrev Job (E : Type) := E × Palette × Shape × Radix.Key × ℕ
abbrev Data (S : Type) := Sparse × S
abbrev Iter (E S : Type) := (Job E × ℕ) × Data S
abbrev Result := ℕ × Frame
abbrev Input (E S : Type) := Iter E S × Result
abbrev Retain := Shape × Radix.Key × ℕ × ℕ

variable {E S : Type} (g : Sink E S)

def size (z : Iter E S) := z.1.1.2.2.1.1
def args (z : Iter E S) : Path :=
  (z.1.1.2.2.1,z.1.1.2.2.2.1,z.1.1.2.2.2.2,z.1.2)

def plan (z : Iter E S × Node) :=
  rebuild (z.1.1.1.2.2.1,z.1.1.1.2.2.2.2,z.2,z.1.1.1.2.1,z.1.2.1)

def code : Code size (fun z : Iter E S => plan (z,stage (args z))) :=
  (stageCode.reindex (u := size) (proj := args) (by fixed_formula) (fun _ => le_rfl)).after
    (Formula.focus (h := fun z : Iter E S × Node =>
      (z.1.1.1.2.2.1,z.1.1.1.2.2.2.2,z.2,z.1.1.1.2.1,z.1.2.1))
      (by certify_cost) rebuildFormula)

def commit (x : Input E S) :=
  Cost.bind (edit.run ((x.2.1,x.2.2.2.1),x.1.2.1)) fun t =>
    keep t (g.run ((x.1.1.1.1,x.1.1.1.2.1,x.2.2),x.1.2.2))

theorem checkedCommit : Checked Bit (fun x => keep x.1.1 (commit g x)) := by
  have pre : Move Bit (fun x : Input E S =>
    (((x.1.1.1.2.2.1,x.1.1.1.2.2.2.1,x.1.1.1.2.2.2.2,x.1.1.2),
      (x.1.1.1.1,x.1.1.1.2.1,x.2.2),x.1.2.2),(x.2.1,x.2.2.2.1),x.1.2.1)) := by certify_cost
  have mid : Move Bit (fun x : (Retain × Task E × S) × (ℕ × Picks) × Sparse =>
      ((x.1.1,x.2.2),x.1.2)) := by certify_cost
  have post : Move Bit (fun x : (Retain × Sparse) × Task E × S =>
      (((x.2.1.1,x.2.1.2.1,x.1.1.1,x.1.1.2.1,x.1.1.2.2.1),x.1.1.2.2.2),x.1.2,x.2.2)) := by
    certify_cost
  exact .pipe (.output (.input pre (.frame edit.checked)) mid)
    (.output (.frame g.checkedRun) post)

def run (z : Iter E S) := Cost.bind (code.run z) fun a => commit g (z,a)

theorem checked : Checked Bit (fun z => keep z.1 (run g z)) :=
  .pipe code.checked (checkedCommit g)

end Stage
end GMP.Near.Reps

/-!
# Bottom-up cache updates along all affected paths
-/

namespace GMP.Near.Reps.Stage

open GMP.Cost GMP.Near.Cell GMP.Near.Fixed GMP.Near.Micro GMP.Queries.Digit
open GMP.Reduction.ArrayCode

variable {E S : Type} {d : Chart} {g : Sink E S} {L : Ledger S} {e : E}
  {A C D k t b i : ℕ} {z : Data S} {p : Palette}

structure Bounds (E S : Type) (C D : ℕ) : Prop where
  send : Overhead C
  node : ∀ x : Iter E S, (code.run x).2 ≤ C*(size x+1)^D
  edit : ∀ x, (Reps.edit.run x).2 ≤ C

theorem bounded (E S : Type) : ∃ C D, Bounds E S C D := by
  obtain ⟨P,pa⟩ := overhead
  obtain ⟨Q,d,qb⟩ := (code (E := E) (S := S)).time
  obtain ⟨K,k,kc⟩ := edit.time
  refine ⟨P+Q+K,d,fun _ => (pa _).trans (by omega),?_,?_⟩
  · exact fun x => (qb x).trans (Nat.mul_le_mul_right _ (by omega))
  intro x
  have h : (edit.run x).2 ≤ K := by simpa using kc x
  omega

def job (e : E) (d : Chart) (p : Palette) (i : ℕ) : Job E :=
  (e,p,d.1,point d i,i)

def packet (d : Chart) (p : Palette) (i k : ℕ) (r : Sparse) :=
  recompute d p r i (active d i k)

def fee (A C D h : ℕ) := C*(h+1)^D + C + charges A C + 2

def Inv (L : Ledger S) (d : Chart) (p : Palette) (i t k : ℕ) (z : Data S) (b : ℕ) :=
  Progress d p z.1 L.requested (L.reports z.2) i k ∧
    L.reserve p z.2 (t+6*(changes d.1-k)) b

theorem stage_value (x : Iter E S) :
    run g x = let w := plan (x,stage (args x))
              let r := edit.run ((w.1,w.2.2.1),x.2.1)
              let h := g.run ((x.1.1.1,x.1.1.2.1,w.2),x.2.2)
              ((write x.2.1 w.1 w.2.2.1,h.1),(code.run x).2+(r.2+h.2+1)+1) := by
  simp only [run,Cost.bind,code.value,commit,edit.value,keep]

theorem evaluate (z : Data S) :
    run g ((job e d p i,k),z) =
      let f := packet d p i k z.1
      let r := edit.run ((key d.1 (active d i k),f.2.1),z.1)
      let h := g.run ((e,p,f),z.2)
      ((save d z.1 (active d i k) f.2.1,h.1),
        (code.run ((job e d p i,k),z)).2+(r.2+h.2+1)+1) := by
  simp only [stage_value,plan,args,job,Cell.stage,rebuild_eq,packet,active,save]

theorem combine {x y z u h : ℕ} (a : x ≤ C*(h+1)^D) (b' : y ≤ C)
    (t : z+u ≤ b+charges A C) : x+(y+z+1)+1+u ≤ b+fee A C D h := by
  unfold fee
  omega

theorem advance (m : Bounds E S C D) (a : Proper d) (law : Law d g e L A)
    (hi : i < Cell.length d) (hk : k < changes d.1)
    (v : Ready (Cell.length d) p) (old : Inv L d p i t k z b) :
    let y := run g ((job e d p i,k),z)
    ∃ b', Inv L d p i t (k+1) y.1 b' ∧ y.2+b' ≤ b+fee A C D d.1.1 := by
  have r := old.1
  have res := old.2
  rw [show t+6*(changes d.1-k) = t+6*(changes d.1-(k+1))+6 by omega] at res
  have safe := (r.frame a hi hk).safe
  obtain ⟨b',reserve,pay,grow,sent⟩ := law.deliver m.send safe v res
  have nxt := r.advance a hi hk grow sent
  simp only [evaluate,packet]
  refine ⟨b',⟨nxt,reserve⟩,?_⟩
  exact combine (m.node ((job e d p i,k),z)) (m.edit _) pay

end GMP.Near.Reps.Stage

namespace GMP.Near.Reps.Stage

open GMP.Cost GMP.Near.Cell GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E S : Type} {d : Chart} {g : Sink E S} {L : Ledger S} {e : E}
  {A C D k t b i : ℕ} {z : Data S} {p : Palette}

def total (x : Job E) := changes x.2.2.1
def totalFormula : Formula Bit (total (E := E)) := by fixed_formula

def sweep (g : Sink E S) (x : Job E × Data S) :=
  Cost.bind (totalFormula.run x.1) fun n => loop n (fun k y => run g ((x.1,k),y)) x.2

theorem checkedSweep (g : Sink E S) : Checked Bit (fun x => keep x.1 (sweep g x)) := by
  have pre : Move Bit (fun v : ℕ × (Job E × ℕ) × Data S =>
      (v.2.1.2,(v.2.1.1,v.1),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × (Job E × ℕ) × Data S =>
      ((v.2.1.1,v.1),v.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame (checked g))) post
  exact letKeep (e := Prod.fst) (Formula.focus (.fst .arg) totalFormula).check
    (checkedDynamic (body := fun x i s => run g ((x,i),s)) it)

def slotsPerUpdate (v : Shape) := 6*changes v
def price (A C D K : ℕ) (v : Shape) := K+(changes v*(fee A C D v.1+2)+1)+1

def Counted (E : Type) (K : ℕ) := ∀ x : Job E, (totalFormula.run x).2 ≤ K
theorem counted (E : Type) : ∃ K, Counted E K := totalFormula.bounded

theorem sweep_spec {K : ℕ} (m : Bounds E S C D) (a : Proper d) (law : Law d g e L A)
    (pay : Counted E K) (hi : i < Cell.length d) (v : Ready (Cell.length d) p)
    (old : Progress d p z.1 L.requested (L.reports z.2) i 0)
    (setup : L.reserve p z.2 (t+slotsPerUpdate d.1) b) :
    let y := sweep g (job e d p i,z)
    ∃ b', Cache d p y.1.1 L.requested (L.reports y.1.2) ∧ L.reserve p y.1.2 t b' ∧
      y.2+b' ≤ b+price A C D K d.1 := by
  have init : Inv L d p i t 0 z b := ⟨old,setup⟩
  obtain ⟨b',⟨nxt,res⟩,cost⟩ := Color.paid_loop
    (n := changes d.1) (c := fee A C D d.1.1)
    (f := fun k y => run g ((job e d p i,k),y)) (Inv L d p i t) init
    (fun _ hk _ _ r => advance m a law hi hk v r)
  rw [Nat.sub_self,Nat.mul_zero,Nat.add_zero] at res
  simp only [sweep,Cost.bind,totalFormula.value]
  refine ⟨b',nxt.finish,res,?_⟩
  have eq : total (job e d p i) = changes d.1 := rfl
  rw [eq]
  have bound := pay (job e d p i)
  unfold price
  omega

end GMP.Near.Reps.Stage
