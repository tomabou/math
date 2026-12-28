import GMP.Queries.Digit.Notify
import GMP.Structures.Files

/-!
# The program for one digit level

The numeric configuration contains the slot bound M, radix F and
place value F^j. No exponentiation is done during an update.
-/

namespace GMP.Queries.Digit.Dynamic

open GMP.Cost GMP.Structures GMP.Structures.Mutations

abbrev Conf := ℕ × ℕ × ℕ
abbrev Book (A : Type) := Conf × Array (Row A)
abbrev Local (A : Type) := Book A × Rings.Data
abbrev Job (A : Type) := Local A × Command (Row A)
abbrev Gap (A : Type) := (Book A × Command (Row A)) × Rings.Pair × Rings.Data

variable {A F : Type}

def header (s : Conf × Row A) : Run ℕ :=
  Cost.bind (Cost.div s.2.2.2.1 s.1.2.2) fun h =>
  Cost.bind (Cost.mod h s.1.2.1) fun d =>
  Cost.bind (Cost.mul s.2.2.1 s.1.2.1) fun p =>
  Cost.bind (Cost.add p d) fun b =>
  Cost.add s.1.1 b

def update (s : Job A) : Run (Gap A) :=
  branch (ret s.2.1)
    (fun _ =>
      Cost.bind (header (s.1.1.1,s.2.2)) fun h =>
      frame Rings.push ((s.1.1,s.2),(h,s.2.2.1),s.1.2))
    (fun _ => frame Rings.pop ((s.1.1,s.2),s.2.2.1,s.1.2))

def examine (z : Gap A) : Run (Notice A) :=
  let M := z.1.1.1.1
  let cmd := z.1.2
  let a := z.1.1.2
  Cost.bind (Files.probe (M,z.2.1.1,cmd.2,a)) fun l =>
  Cost.bind (Files.probe (M,z.2.1.2,cmd.2,a)) fun r =>
  notify (cmd,l,r)

def finish (z : Gap A) : Run (Local A × Notice A) :=
  Cost.bind (examine z) fun p =>
  let v := Cost.edit ((z.1.1.1,z.2.2,p),z.1.1.2) z.1.2.2.1 z.1.2.2
  ((((v.1.1.1,v.1.2),v.1.1.2.1),v.1.1.2.2),v.2)

def change (s : Job A) : Run (Local A × Notice A) :=
  Cost.bind (update s) finish

section
variable [Field F] [DecidableEq F]

theorem header_checked (_h : Scalar F A) : Expr F (header (A := A)) := by certify_cost

theorem update_checked (h : Scalar F A) : Checked F (update (A := A)) := by
  certify_cost [header_checked h,Rings.push_checked (F := F),Rings.pop_checked (F := F)]

theorem examine_checked (h : Scalar F A) : Expr F (examine (A := A)) := by
  certify_cost

theorem finish_checked (h : Scalar F A) : Checked F (finish (A := A)) := by
  certify_cost [examine_checked h]

theorem change_checked (h : Scalar F A) : Checked F (change (A := A)) := by
  certify_cost [update_checked h,finish_checked h]
end

theorem header_cost (s : Conf × Row A) : (header s).2 = 9 := rfl

theorem update_cost (s : Job A) : (update s).2 ≤ 24 := by
  cases e : s.2.1 <;> simp [update,branch,ret,e,Cost.bind,frame,header_cost,
    Rings.push_cost,Rings.pop_cost]

theorem examine_cost (z : Gap A) : (examine z).2 ≤ 12 := by
  simp only [examine,Cost.bind,Files.probe_cost]
  have h := notify_bound (z.1.2,(Files.probe (z.1.1.1.1,z.2.1.1,z.1.2.2,z.1.1.2)).1,
    (Files.probe (z.1.1.1.1,z.2.1.2,z.1.2.2,z.1.1.2)).1)
  omega

theorem finish_cost (z : Gap A) : (finish z).2 ≤ 14 := by
  have := examine_cost z
  simp only [finish,Cost.bind,edit,Cost.write]
  omega

theorem change_cost (s : Job A) : (change s).2 ≤ 39 := by
  have := update_cost s
  have h := finish_cost (update s).1
  simp only [change,Cost.bind]
  omega

theorem update_push (M F t : ℕ) (a : Array (Row A)) (d : Rings.Data) (x : Row A) :
    (update ((((M,F,t),a),d),true,x)).1 =
      ((((M,F,t),a),true,x),(Rings.push ((M+name F t x,slot x),d)).1) := rfl

theorem update_pop (u : Book A) (d : Rings.Data) (x : Row A) :
    (update ((u,d),false,x)).1 =
      ((u,false,x),(Rings.pop (slot x,d)).1) := rfl

theorem finish_val (z : Gap A) :
    (finish z).1 = (((z.1.1.1,z.1.1.2.setIfInBounds (slot z.1.2.2) z.1.2.2),z.2.2),
      (examine z).1) := rfl

end GMP.Queries.Digit.Dynamic
