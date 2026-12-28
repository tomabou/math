import GMP.Near.Jump.Atoms

/-!
# One sequential fill for the ancestor table
-/

namespace GMP.Near.Jump

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode GMP.Near.Sample GMP.Near.Virtual

abbrev Place := ℕ × ℕ × ℕ

def decodeSlot (x : Input) (i : ℕ) :=
  Cost.bind (Cost.add x.1.1 1) fun n =>
  Cost.bind (Cost.div i x.1.2) fun q =>
  Cost.bind (Cost.div q n) fun k =>
  Cost.bind (Cost.mod q n) fun d =>
  Cost.bind (Cost.mod i x.1.2) fun v =>
  ret (k,d,v)

def fetch (x : Args) (p : Place) :=
  branch (Cost.eq p.2.1 0)
    (fun _ =>
      branch (Cost.eq p.1 0) (fun _ => ret p.2.2) fun _ =>
      Cost.bind (Cost.sub p.1 1) fun k =>
      readFloor x k p.2.2)
    (fun _ =>
      branch (Cost.eq p.2.1 1)
        (fun _ =>
          branch (Cost.eq p.1 0) (fun _ => readParent x.1.2 p.2.2) fun _ =>
          Cost.bind (Cost.sub p.1 1) fun k =>
          access x.2 x.1.1.1 x.1.1.2 k x.1.1.1 p.2.2)
        (fun _ =>
          Cost.bind (Cost.sub p.2.1 1) fun d =>
          Cost.bind (access x.2 x.1.1.1 x.1.1.2 p.1 d p.2.2) fun w =>
          access x.2 x.1.1.1 x.1.1.2 p.1 1 w))

def step (i : ℕ) (x : Input) (t : Array ℕ) :=
  Cost.bind (decodeSlot x i) fun p =>
  Cost.bind (fetch (x,t) p) fun v =>
  Cost.write t i v

def capacity (x : Input) :=
  Cost.bind (Cost.add x.1.1 1) fun p =>
  Cost.bind (Cost.mul 37 p) fun q =>
  Cost.mul q x.1.2

def setup (x : Input) :=
  Cost.bind (capacity x) fun n =>
  Cost.bind (alloc n 0) fun t =>
  loop n (fun i => step i x) t

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprFetch : Expr F (fun z : Args × Place => fetch z.1 z.2) := by
  unfold fetch
  apply Expr.branch
  · certify_cost
  · apply Expr.branch
    · certify_cost
    · certify_cost
    apply letExpr
    · certify_cost
    have map : View F (fun z : (Args × Place) × ℕ => (z.1.1,z.2,z.1.2.2.2)) := by certify_cost
    exact .input map exprReadFloor
  certify_cost

theorem checkedStep : Checked F (fun z : ℕ × Input × Array ℕ =>
    keep z.2.1 (step z.1 z.2.1 z.2.2)) := by
  unfold step
  apply letKeep
  · certify_cost
  apply letKeep
  · exact .input (.pair (.snd (.fst .arg)) (.snd .arg)) exprFetch
  exact editKeep (.comp .fst (.comp .fst .snd)) (.fst (.fst (.fst .arg))) (.snd .arg)

theorem checkedSetup : Checked F (fun x => keep x (setup x)) := by
  have mk := Checked.extend (F := F) (X := Input × ℕ) .index (.snd .arg) (.lit .index 0)
  have check : Checked F (fun z : ℕ × (Input × ℕ) × Array ℕ =>
      keep z.2.1 (step z.1 z.2.1.1 z.2.2)) := by
    have perm : Move F (fun z : ℕ × (Input × ℕ) × Array ℕ =>
      (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
    have finish : Move F (fun z : ℕ × Input × Array ℕ => ((z.2.1,z.1),z.2.2)) := by certify_cost
    exact .output (.input perm (.frame checkedStep)) finish
  have work := checkedLoop (n := fun z : Input × ℕ => z.2)
    (body := fun i z => step i z.1) (.snd .arg) check
  have done := Checked.output (Checked.pipe mk work) (.split .fst .arg)
  unfold setup
  apply letKeep
  · certify_cost
  exact done

end Syntax

variable {D U k d v i : ℕ} {t : Array ℕ} {z : Journal}

theorem fetch_spec (D U d v : ℕ) (t : Array ℕ) (z : Journal) (hk : k ≤ 36) :
    let y := fetch (((D,U),z),t) (k,d,v)
    y.1 = advance t z D U k d v ∧ y.2 ≤ 255 := by
  obtain ⟨eq,cost⟩ := floor_spec t z D U v (show k-1 ≤ 36 by omega)
  simp only [fetch,advance,Cost.bind,Cost.sub,Cost.eq,branch,parent_eq,access_eq,ret]
  by_cases zero : d = 0
  · by_cases base : k = 0
    · simp [zero,base]
    simp [zero,base,eq]
    omega
  by_cases one : d = 1 <;> by_cases base : k = 0 <;> simp [zero,one,base]

theorem capacity_eq (D U : ℕ) (z : Journal) :
    capacity ((D,U),z) = (cells D U,5) := rfl

theorem step_spec (D U : ℕ) (t : Array ℕ) (z : Journal) (hk : k ≤ 36)
    (hd : d ≤ D) (hv : v < U) :
    let y := step (address D U k d v) ((D,U),z) t
    y.1 = t.setIfInBounds (address D U k d v) (advance t z D U k d v) ∧ y.2 ≤ 268 := by
  obtain ⟨p,q,r⟩ := decode (k := k) hd hv
  have decoded : decodeSlot ((D,U),z) (address D U k d v) = ((k,d,v),10) := by
    simp [decodeSlot,Cost.bind,Cost.add,Cost.mod,Cost.div,ret,p,q,r]
  obtain ⟨eq,cost⟩ := fetch_spec D U d v t z hk
  simp only [step,Cost.bind,decoded,eq,Cost.write]
  exact ⟨trivial,by omega⟩

end GMP.Near.Jump
