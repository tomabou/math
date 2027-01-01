import FastLDMI.PressAudit.Cost

/-! Reference and mutation lemmas for passing representations through a loop. -/

namespace FastLDMI.PressAudit
open LDMI Steps
open scoped Matrix

noncomputable section
variable {V U W H K A B : Type}

/-- A register read and one transfer of control. -/
def branch (b : Bool) (x y : Unit → Count A) : Count A := do
  let t ← charge (Pulse.ref b)
  if t then x () else y ()

theorem branch_charge (b : Bool) (x y : Unit → Pulse A) :
    branch b (fun i => charge (x i)) (fun i => charge (y i)) =
      charge (Pulse.test b x y) := by
  cases b <;> rfl

/-- A reference and a continuation. The two references can have distinct
physical types, such as a column descriptor and its denotation. -/
theorem local_ref {X Y : Type} {f : A → B} (x : X) (y : Y) {u : X → Count A}
    {v : Y → Pulse B} (e : denotes f (u x) = charge (v y)) :
    denotes f (charge (Pulse.ref x) >>= u) = charge (Pulse.ref y >>= v) := by
  rw [denotes_iff] at e ⊢
  exact ⟨e.1,congrArg (2+·) e.2⟩

theorem by_state {f : A → B} (l : List V) (p : V → Pulse U)
    (a : A) (s : U → A → Count A) (t : U → B → Pulse B)
    (e : ∀ u a, denotes f (s u a) = charge (t u (f a))) :
    denotes f (roll l (fun i => charge (p i)) a s) = charge (Pulse.roll l p (f a) t) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let z := roll l (fun i => charge (p i)) a s
    let q := Pulse.roll l p (f a) t
    have zv : f z.value = q.val := ((denotes_iff ..).mp ih).1
    have zt : z.cost = q.time := ((denotes_iff ..).mp ih).2
    obtain ⟨v,w⟩ := (denotes_iff ..).mp (e (p i).val z.value)
    rw [denotes_iff,roll,Pulse.roll]
    change f (s (p i).val z.value).value = (t (p i).val q.val).val ∧
      4 + (p i).time + 1 + z.cost + 1 + (s (p i).val z.value).cost =
      4 + (p i).time + 1 + q.time + 1 + (t (p i).val q.val).time
    rw [v,w,zv,zt]
    exact ⟨rfl,rfl⟩

end
end FastLDMI.PressAudit
