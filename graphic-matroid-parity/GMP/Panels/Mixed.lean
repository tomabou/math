import GMP.Panels.Calls

/-!
# Normalizing and testing a mixed comparison
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch

variable {S : Type} (q : Directory S) (H : Tools S)

abbrev Middle := Keys × Reply
abbrev HighData := Keys × Reply × Reply
abbrev LowData := Keys × Reply × Reply × Reply

def judgeHigh (x : HighData) := high x.1 x.2.1 x.2.2
def judgeLow (x : LowData) := regular x.1 x.2.1 x.2.2.1 x.2.2.2

def upperOnly (p : S × Middle) : Run (S × Alert) :=
  Cost.bind (frame (simple H).run (p.2,p.1,p.2.1,4,exclude p.2.2)) fun t =>
  Short.finish judgeHigh (t.2.1,t.1.1,t.1.2,t.2.2)

def ordinaryOnly (p : S × Middle) : Run (S × Alert) :=
  Cost.bind (frame (simple H).run (p.2,p.1,p.2.1,0,exclude p.2.2)) fun t =>
  Cost.bind (frame (simple H).run ((t.1,t.2.2),t.2.1,t.1.1,0,free)) fun z =>
  Short.finish judgeLow (z.2.1,z.1.1.1,z.1.1.2,z.1.2,z.2.2)

def privateFirst (p : S × Keys × Bool) : Run (S × Alert) :=
  Cost.bind (frame q.seek.run (p.2,p.1,p.2.1,3,free)) fun t =>
  branch (ret t.2.2.1)
    (fun _ => branch (ret t.1.2)
      (fun _ => upperOnly H (t.2.1,t.1.1,t.2.2))
      (fun _ => ordinaryOnly H (t.2.1,t.1.1,t.2.2)))
    (fun _ => ret (t.2.1,eraseR))

def inverse (p : S × Keys × Bool) : Run (S × Alert) :=
  Cost.bind (privateFirst q H (p.1,(p.2.1.1,p.2.1.2.2,p.2.1.2.1),p.2.2))
    (Short.finish reflect)

theorem upperOnly_checked : Checked Bit (upperOnly H) := by
  certify_cost [Checked.frame (W := Middle) (simple H).checked,
    Short.finish_checked (S := S) (f := judgeHigh) high_expr]

theorem ordinaryOnly_checked : Checked Bit (ordinaryOnly H) := by
  certify_cost [Checked.frame (W := Middle) (simple H).checked,
    Checked.frame (W := Middle × Reply) (simple H).checked,
    Short.finish_checked (S := S) (f := judgeLow) regular_expr]

theorem privateFirst_checked : Checked Bit (privateFirst q H) := by
  certify_cost [Checked.frame (W := Keys × Bool) q.seek.checked,upperOnly_checked H,
    ordinaryOnly_checked H]

theorem inverse_checked : Checked Bit (inverse q H) := by
  certify_cost [privateFirst_checked q H,Short.finish_checked (S := S) reflect_expr]

/-- Kind tags 0 single, 1 private entrance, 2 high exit. -/
def route (p : Keys × S × ℕ × ℕ) : Run (S × Alert) :=
  let a := p.2.2.1
  let b := p.2.2.2
  let s := p.2.1
  let k := p.1
  branch (Cost.eq k.2.1 k.2.2)
    (fun _ => branch (Cost.eq a 1) (fun _ => tryOne q (s,k,3)) (fun _ => trySingle H (s,k)))
    (fun _ => branch (Cost.eq a 1)
      (fun _ => branch (Cost.eq b 1) (fun _ => tryTwo q (s,k)) (fun _ =>
        Cost.bind (Cost.eq b 2) fun flag => inverse q H (s,k,flag)))
      (fun _ => branch (Cost.eq b 1)
        (fun _ => Cost.bind (Cost.eq a 2) fun flag => privateFirst q H (s,k,flag))
        (fun _ => singles H (s,k))))

theorem route_checked : Checked Bit (route q H) := by
  certify_cost [tryOne_checked q,trySingle_checked H,tryTwo_checked q,
    inverse_checked q H,privateFirst_checked q H,singles_checked H]

def odd (p : S × Keys) : Run (S × Alert) :=
  Cost.bind (frame H.kind.run (p.2,p)) (route q H)

theorem odd_checked : Checked Bit (odd q H) := by
  certify_cost [Checked.frame (W := Keys) H.kind.checked,route_checked q H]

end GMP.Panels.Short
