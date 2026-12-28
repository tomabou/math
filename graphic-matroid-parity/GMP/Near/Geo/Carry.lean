import GMP.Near.Geo.Process

/-!
# Work in the insertion front

An insertion contributes one pending item at each height. Building
a block clears exactly its length in pending items. These identities
hold for every prefix, including the last full block.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

def span (n h : ℕ) := if Block.fire n h then 2^h else 0
def started (n j : ℕ) := ∑ h ∈ Finset.range j, Block.amount n h
def fresh (n j : ℕ) := ∑ h ∈ Finset.range j, span n h
def pending (n j : ℕ) := j*n - started n j

theorem fresh_zero (n : ℕ) : fresh n 0 = 0 := by simp [fresh]

theorem fresh_succ (n j : ℕ) : fresh n (j+1) = fresh n j+span n j :=
  Finset.sum_range_succ _ _

theorem started_le (n j : ℕ) : started n j ≤ j*n := by
  refine le_trans (Finset.sum_le_sum (s := Finset.range j)
    (g := fun _ => n) (fun h _ => Nat.div_mul_le_self _ _)) ?_
  simp

theorem started_next (n j : ℕ) : started (n+1) j = started n j + fresh n j := by
  simp only [started,fresh,Block.amount_step,span,Finset.sum_add_distrib]

theorem pending_next (n j : ℕ) : fresh n j + pending (n+1) j = pending n j + j := by
  have a := started_le n j
  have b := started_le (n+1) j
  rw [started_next,Nat.mul_succ] at b
  rw [pending,pending,started_next,Nat.mul_succ]
  omega

namespace Carry

variable {X : Type} {d : X → Data}

def info (x : Data) := (x.1.h,size x)
def headOf (d : X → Data) (x : X) := info (d x)

def work (d : X → Data) (v : X × ℕ) := (d v.1).1.work

def limit (d : X → Data) (v : X × ℕ) :=
  let a := headOf d v.1
  if v.2 ≤ a.1 then v.2 else a.1

def token (d : X → Data) (v : (X × ℕ) × ℕ) :=
  let a := headOf d v.1.1
  let n := a.2
  (decide (n%v.2 = 0),v.1.2,n/v.2-1)

def command (d : X → Data) (v : X × ℕ) := token d (v,2^limit d v)

theorem limit_le (d : X → Data) (z : X × ℕ) : limit d z ≤ work d z := by
  change (if z.2 ≤ (d z.1).1.h then z.2 else (d z.1).1.h) ≤
    (d z.1).1.k+(d z.1).1.h+(d z.1).1.lists
  split <;> omega

def commandCode (a : Formula Bit (headOf d)) : Code (work d) (command d) := by
  let test : Formula Bit (limit d) := by unfold limit; fixed_formula [a]
  let slot : Formula Bit (token d) := by unfold token; fixed_formula [a]
  have le : Poly (work d) (limit d) := (Poly.param _).mono (limit_le d)
  exact (powerCode test le).after slot

theorem command_eq {v : X} {h n : ℕ} (hn : size (d v) = n+1) (hh : h ≤ (d v).1.h) :
    command d (v,h) = (decide (Block.fire n h),Block.recent (n+1) h) := by
  simp only [command,token,limit,headOf,info,hh,hn,ite_true,Block.fire,Block.recent]

end Carry
end GMP.Near.Geo

/-!
# Iteration over the carry positions

The same code drives merging the permutation and, separately,
the registration of products in the lists.
-/

namespace GMP.Near.Geo.Carry

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X S : Type} {d : X → Data}
variable (act : (X × Block) × S → Run S)

def yes (z : ((X × ℕ) × S) × Bool × Block) := act ((z.1.1.1,z.2.2),z.1.2)

def pulse (z : ((X × ℕ) × S) × Bool × Block) :=
  branch (ret z.2.1) (fun _ => yes act z) (fun _ => ret z.1.2)

theorem checkedPulse (ha : Checked Bit (fun z => keep z.1 (act z))) :
    Checked Bit (fun z => keep z.1.1 (pulse act z)) := by
  have pre : Move Bit (fun z : ((X × ℕ) × S) × Bool × Block =>
      (z.1.1.2,(z.1.1.1,z.2.2),z.1.2)) := by certify_cost
  have post : Move Bit (fun z : ℕ × (X × Block) × S =>
      ((z.2.1.1,z.1),z.2.2)) := by certify_cost
  have hb := Checked.output (.input pre (.frame ha)) post
  exact branchKeep (e := fun z : ((X × ℕ) × S) × Bool × Block => z.1.1)
    (y := yes act) (z := fun z => ret z.1.2) (.value .bit (.fst (.snd .arg)))
    hb (.value .fst)

variable (a : Formula Bit (headOf d))

def tick (a : Formula Bit (headOf d)) (v : (X × ℕ) × S) :=
  Cost.bind ((commandCode a).run v.1) fun t => pulse act (v,t)

theorem checkedTick (ha : Checked Bit (fun z => keep z.1 (act z))) :
    Checked Bit (fun z => keep z.1 (tick act a z)) :=
  .pipe (checkedLeft (commandCode a).checked) (checkedPulse act ha)

def height (d : X → Data) (x : X) := (headOf d x).1+1
def heightFormula (a : Formula Bit (headOf d)) : Formula Bit (height d) :=
  (a.left .index).add (Formula.pure .index (.lit .index 1))

def process (a : Formula Bit (headOf d)) (v : X × S) :=
  Cost.bind ((heightFormula a).run v.1) fun n =>
    loop n (fun i y => tick act a ((v.1,i),y)) v.2

theorem checked (ha : Checked Bit (fun z => keep z.1 (act z))) :
    Checked Bit (fun z => keep z.1 (process act a z)) := by
  have pre : Move Bit (fun v : ℕ × (X × ℕ) × S =>
      (v.2.1.2,(v.2.1.1,v.1),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × (X × ℕ) × S =>
      ((v.2.1.1,v.1),v.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame (checkedTick act a ha))) post
  exact letKeep (e := Prod.fst) (Formula.focus (.fst .arg) (heightFormula a)).check (checkedDynamic
    (body := fun x i y => tick act a ((x,i),y)) it)

end GMP.Near.Geo.Carry

/-!
# Prefix accounting for carrying
-/

namespace GMP.Near.Geo.Carry

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X S : Type} {d : X → Data}
variable (act : (X × Block) × S → Run S) (a : Formula Bit (headOf d))
variable (x : X) (n : ℕ) (P : ℕ → S → Prop) (k : ℕ)

structure Step (d : X → Data) : Prop where
  size_eq : size (d x) = n+1
  idle : ∀ h, h ≤ (d x).1.h → ¬Block.fire n h → ∀ y, P h y → P (h+1) y
  next : ∀ h, h ≤ (d x).1.h → Block.fire n h → ∀ y, P h y →
    let r := act ((x,Block.recent (n+1) h),y)
    P (h+1) r.1 ∧ r.2 ≤ k*(2^h+1)

theorem tick_bound (step : Step (d := d) act x n P k) {h t : ℕ} {y : S}
    (low : h ≤ (d x).1.h) (valid : P h y) (paid : ((commandCode a).run (x,h)).2 ≤ t) :
    let r := tick act a ((x,h),y)
    P (h+1) r.1 ∧ r.2+2 ≤ (t+k+4)*(span n h+1) := by
  have eq := ((commandCode a).value (x,h)).trans (command_eq step.size_eq low)
  by_cases f : Block.fire n h
  · obtain ⟨ok,cost⟩ := step.next h low f y valid
    simp only [tick,Cost.bind_val,Cost.bind_cost,eq,pulse,branch,ret,
      decide_eq_true_eq,ite_eq_left f,yes,span]
    refine ⟨ok,?_⟩
    rw [Nat.mul_succ] at cost ⊢
    have b := Nat.mul_le_mul_right (2^h) (show k ≤ t+k+4 by omega)
    omega
  simp only [tick,Cost.bind_val,Cost.bind_cost,eq,pulse,branch,ret,
    decide_eq_true_eq,ite_eq_right f,span,Nat.zero_add,Nat.mul_one]
  exact ⟨step.idle h low f y valid,by omega⟩

theorem loop_bound (step : Step (d := d) act x n P k) {t : ℕ} {y : S} (valid : P 0 y)
    (paid : ∀ h, ((commandCode a).run (x,h)).2 ≤ t)
    {j : ℕ} (low : j ≤ (d x).1.h+1) :
    let r := loop j (fun i s => tick act a ((x,i),s)) y
    P j r.1 ∧ r.2 ≤ (t+k+4)*(fresh n j+j)+1 := by
  induction j with
  | zero =>
    rw [loop_zero,fresh_zero]
    exact ⟨valid,by simp⟩
  | succ j ih =>
    have small : j ≤ (d x).1.h := Nat.le_of_succ_le_succ low
    obtain ⟨ok,b⟩ := ih (Nat.le_succ_of_le small)
    obtain ⟨v,c⟩ := tick_bound act a x n P k step small ok (paid j)
    simp only [loop_succ,fresh_succ]
    refine ⟨v,?_⟩
    rw [show fresh n j + span n j+(j+1) = fresh n j+j+(span n j+1) by omega, Nat.mul_add]
    omega

end GMP.Near.Geo.Carry

namespace GMP.Near.Geo.Carry

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X S : Type} {d : X → Data}
variable (act : (X × Block) × S → Run S) (a : Formula Bit (headOf d))

def factor (d : X → Data) (x : X) := (d x).1.work

theorem price {k : X → ℕ} (small : Poly (factor d) k) :
    ∃ B, Poly (factor d) B ∧ ∀ x n P y, Step (d := d) act x n P (k x) →
      P 0 y → let r := process act a (x,y)
      P ((d x).1.h+1) r.1 ∧ r.2 ≤ B x*(fresh n ((d x).1.h+1)+1) := by
  obtain ⟨A,p,u⟩ := (commandCode a).time
  obtain ⟨C,head⟩ := (heightFormula a).bounded
  let t x := A*(factor d x+1)^p
  have pt : Poly (factor d) t := ⟨A,p,fun _ => le_rfl⟩
  have ph : Poly (factor d) (fun x => (d x).1.h+1) := by
    refine ((Poly.param _).plus 1).mono (fun x => ?_)
    unfold factor Dim.work
    omega
  refine ⟨_,((((pt.add small).plus 4).mul (ph.plus 1)).plus (C+2)),?_⟩
  intro x n P y step hy
  obtain ⟨ok,cost⟩ := loop_bound act a x n P _ step hy (t := t x)
    (fun h => u (x,h)) le_rfl
  simp only [process,Cost.bind_val,Cost.bind_cost,(heightFormula a).value]
  refine ⟨ok,?_⟩
  have h := head x
  change ((heightFormula a).run x).2 +
    (loop ((d x).1.h+1) (fun i s => tick act a ((x,i),s)) y).2+1 ≤ _
  rw [Nat.mul_add] at cost
  rw [Nat.mul_succ]
  have b := Nat.mul_le_mul_right (fresh n ((d x).1.h+1))
    (show t x+k x+4 ≤ (t x+k x+4)*((d x).1.h+1+1)+(C+2) by rw [Nat.mul_succ]; omega)
  have l : (t x+k x+4)*((d x).1.h+1+1) =
      (t x+k x+4)*((d x).1.h+1)+(t x+k x+4) := Nat.mul_succ _ _
  omega

end GMP.Near.Geo.Carry

/-!
# The checked carry routine for sorted ranks
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Queries.Digit GMP.Reduction.ArrayCode

def dataInfo : Formula Bit (Carry.headOf (id : Data → Data)) := by
  unfold Carry.headOf Carry.info Geo.size
  fixed_formula

def sort := Carry.process fill dataInfo

theorem checkedSort : Checked Bit (fun z => keep z.1 (sort z)) :=
  Carry.checked fill dataInfo checkedFill

theorem factor_mul (a b c : ℕ) : a*(b*c+1) ≤ a*(c+1)*(b+1) := by
  rw [Nat.mul_assoc a (c+1),Nat.mul_succ (c+1) b,Nat.succ_mul c b,Nat.mul_comm b c]
  exact Nat.mul_le_mul_left _ (by omega)

theorem sort_spec : ∃ B, Poly (fun d : Data => d.1.work) B ∧
    ∀ d n p, Stage d n 0 p → let r := sort (d,p)
    Indexed (d,r.1) (size d) ∧ r.2 ≤ B d*(fresh n (d.1.h+1)+1) := by
  obtain ⟨c,e,h⟩ := fill_time
  let f := Carry.factor (id : Data → Data)
  let t d := c*(f d+1)^e
  have pt : Poly f t := ⟨c,e,fun _ => le_rfl⟩
  have pk : Poly f (fun d => d.1.k+1) := by
    refine ((Poly.param _).plus 1).mono (fun x => ?_)
    change x.1.k+1 ≤ x.1.k+x.1.h+x.1.lists+1
    omega
  obtain ⟨B,pb,b⟩ := Carry.price fill dataInfo (pt.mul pk)
  refine ⟨B,pb,?_⟩
  intro d n p s
  have step : Carry.Step fill d n (Stage d n) (t d*(d.1.k+1)) id := by
    refine ⟨s.span,fun _ l o _ v => v.idle l o,?_⟩
    intro j l fire q a
    refine ⟨stage_fill a l fire,?_⟩
    let u := Block.recent (n+1) j
    have free : Fresh d n j u := ⟨s.span,(Block.new l fire).1,(Block.new l fire).2⟩
    have cost := h ((d,u),q)
    rw [steps_eq free] at cost
    exact cost.trans (factor_mul (t d) (2^j) d.1.k)
  obtain ⟨v,cost⟩ := b d n _ p step s
  exact ⟨v.done,cost⟩

end GMP.Near.Geo
