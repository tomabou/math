import GMP.Near.Jump.Rule

/-!
# Scalar ancestor access

The fixed bound on the number of scales is compiled by recursion on
the program, not by a unit-cost exponentiation operation.
-/

namespace GMP.Near.Jump

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Cost GMP.Reduction.ArrayCode

def power : ℕ → Token → Run ℕ
  | 0,_ => ret 1
  | n+1,x =>
    branch (Cost.eq x.2 0) (fun _ => ret 1) fun _ =>
    Cost.bind (Cost.sub x.2 1) fun k =>
    Cost.bind (power n (x.1,k)) fun p =>
    Cost.mul p x.1

def access (t : Array ℕ) (D U k d v : ℕ) :=
  Cost.bind (Cost.add D 1) fun w =>
  Cost.bind (Cost.mul k w) fun i =>
  Cost.bind (Cost.add i d) fun j =>
  Cost.bind (Cost.mul j U) fun x =>
  Cost.bind (Cost.add x v) fun p =>
  Cost.read t p 0

def readEntry (z : Journal) (v : ℕ) :=
  Cost.bind (Cost.mul 2 v) fun e =>
  Cost.read z e (0,0,0)

def readParent (z : Journal) (v : ℕ) :=
  Cost.bind (readEntry z v) fun y =>
  branch (Cost.eq y.1 0) (fun _ => ret v) (fun _ => ret y.1)

abbrev Input := (ℕ × ℕ) × Journal
abbrev Args := Input × Array ℕ

def readFloor (x : Args) (k v : ℕ) :=
  Cost.bind (access x.2 x.1.1.1 x.1.1.2 k 0 v) fun w =>
  Cost.bind (readEntry x.1.2 w) fun y =>
  Cost.bind (power 36 (x.1.1.1,k)) fun p =>
  Cost.bind (Cost.div y.2.1 p) fun j =>
  Cost.bind (Cost.mod j x.1.1.1) fun d =>
  access x.2 x.1.1.1 x.1.1.2 k d w

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprPower (n : ℕ) : Expr F (power n) := by
  induction n with
  | zero => exact .value .index (.lit .index 1)
  | succ n ih =>
    change Expr F (fun x => power (n+1) x)
    simp only [power]
    apply Expr.branch
    · certify_cost
    · certify_cost
    apply letExpr
    · certify_cost
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) ih
    certify_cost

theorem exprAccess : Expr F (fun x : Array ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    access x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by certify_cost

theorem exprReadEntry : Expr F (fun x : Journal × ℕ => readEntry x.1 x.2) := by certify_cost

theorem exprReadParent : Expr F (fun x : Journal × ℕ => readParent x.1 x.2) := by certify_cost

theorem exprReadFloor : Expr F (fun z : Args × ℕ × ℕ => readFloor z.1 z.2.1 z.2.2) := by
  unfold readFloor
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply letExpr
  · have mv : View F (fun z : ((Args × ℕ × ℕ) × ℕ) × Entry =>
        (z.1.1.1.1.1.1,z.1.1.2.1)) := by certify_cost
    exact .input mv (exprPower 36)
  certify_cost

end Syntax

variable {D U k n v : ℕ} {z : Journal} {t : Array ℕ}

theorem power_spec (D : ℕ) (hk : k ≤ n) :
    (power n (D,k)).1 = D^k ∧ (power n (D,k)).2 ≤ 6*n := by
  induction n generalizing k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero hk]
    exact ⟨rfl,le_rfl⟩
  | succ n ih =>
    cases k with
    | zero =>
      simp [power,branch,Cost.eq,ret]
      omega
    | succ k =>
      obtain ⟨eq,cost⟩ := ih (Nat.le_of_succ_le_succ hk)
      simp only [power,branch,Cost.eq,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,
        ite_false,Cost.bind,Cost.sub,Nat.add_sub_cancel,Cost.mul,eq,pow_succ]
      exact ⟨trivial,by omega⟩

theorem access_eq (t : Array ℕ) (D U k d v : ℕ) :
    access t D U k d v = (get t D U k d v,11) := rfl

theorem entry_eq (z : Journal) (v : ℕ) : readEntry z v = (record z (enter v),3) := rfl

theorem parent_eq (z : Journal) (v : ℕ) :
    readParent z v = ((if parent z v = 0 then v else parent z v),6) := by
  by_cases eq : (record z (enter v)).1 = 0 <;>
    simp [readParent,Cost.bind,entry_eq,branch,Cost.eq,ret,parent,eq]

theorem floor_spec (t : Array ℕ) (z : Journal) (D U v : ℕ) (hk : k ≤ 36) :
    let y := readFloor (((D,U),z),t) k v
    y.1 = floorNext t z D U k v ∧ y.2 ≤ 249 := by
  obtain ⟨eq,cost⟩ := power_spec D hk
  simp only [readFloor,Cost.bind,access_eq,entry_eq,eq,Cost.div,Cost.mod,floorNext,depth]
  exact ⟨trivial,by omega⟩

end GMP.Near.Jump
