import GMP.Panels.Joint
import GMP.Panels.Ladder

/-!
# The upward realization loop

Only one array cell is overwritten at each step. The former
virtual pair at that index is replaced by the two realized names.
-/

namespace GMP.Panels.Commit

open GMP.Cost

abbrev Circuit (S : Type) := (ℕ × Stack.Buffer) × Book × S

variable {S : Type} (E : Staged S)

def upper (h d : ℕ) : Run ℕ :=
  branch (Cost.eq d h) (fun _ => ret d) (fun _ => Cost.add d 1)

def layer (z : ℕ × Circuit S) : Run (Circuit S) :=
  let h := z.2.1.1
  let a := z.2.1.2
  Cost.bind (Cost.add z.1 1) fun d =>
  Cost.bind (upper h d) fun j =>
  Cost.bind (Cost.read a z.1 (0,0)) fun l =>
  Cost.bind (Cost.read a d (0,0)) fun p =>
  Cost.bind (Cost.read a j (0,0)) fun r =>
  Cost.bind (frame (choose E) (((h,d),a),z.2.2,h,d,l,p,r)) fun t =>
  let u := edit ((t.1.1.1,t.2.1),t.1.2) t.1.1.2 t.2.2
  (((u.1.1.1,u.1.2),u.1.1.2),u.2)

def realize (z : Circuit S) : Run (Circuit S) :=
  Cost.loop z.1.1 (fun i p => layer E (i,p)) z

theorem layer_checked : Checked Bit (layer E) := by
  unfold layer upper
  certify_cost [Checked.frame (W := (ℕ × ℕ) × Stack.Buffer) (choose_checked E)]

theorem realize_checked : Checked Bit (realize E) := by
  certify_cost [layer_checked E]

def higher (h d : ℕ) : ℕ := if d = h then d else d+1

theorem upper_eq (h d : ℕ) :
    upper h d = (higher h d, if d = h then 2 else 3) := by
  by_cases e : d = h <;> simp [upper,higher,branch,Cost.eq,Cost.add,ret,e]

theorem upper_le {h d : ℕ} (bound : d ≤ h) : higher h d ≤ h := by
  unfold higher
  split <;> omega

theorem upper_ge (h d : ℕ) : d ≤ higher h d := by unfold higher; split <;> omega

def overhead (h d : ℕ) := (if d = h then 2 else 3)+11

theorem overhead_le (h d : ℕ) : overhead h d ≤ 14 := by unfold overhead; split <;> decide

variable {h i : ℕ} {a : Stack.Buffer} {l p r : Pair ℕ}

theorem layer_eq (b : Book) (s : S)
    (left : a[i]? = some l) (now : a[i+1]? = some p)
    (right : a[higher h (i+1)]? = some r) :
    let z := choose E ((b,s),h,i+1,l,p,r)
    layer E (i,(h,a),b,s) =
      (((h,a.setIfInBounds (i+1) z.1.2),z.1.1),z.2+overhead h (i+1)) := by
  simp only [layer,Cost.bind,Cost.add,upper_eq,Cost.read,left,now,right,Option.getD_some,
    frame,edit,Cost.write,overhead,Prod.mk.injEq,true_and]
  omega

end GMP.Panels.Commit
