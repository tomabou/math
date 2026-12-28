import GMP.Near.Micro.Code

/-!
# Bounded loops in a table-entry algorithm
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

variable {X S : Type}

def sweep (g : ℕ → S → S) (s : S) : ℕ → S
  | 0 => s
  | i+1 => g i (sweep g s i)

theorem sweep_spec {g : ℕ → S → S} {s : S} {n : ℕ} (P : ℕ → S → Prop)
    (init : P 0 s)
    (step : ∀ i < n, ∀ y, P i y → P (i+1) (g i y)) :
    P n (sweep g s n) := by
  induction n with
  | zero => exact init
  | succ n ih => exact step n (Nat.lt_succ_self _) _ (ih fun i hi => step i (Nat.lt_succ_of_lt hi))

def body (f : X × ℕ × S → Run S) (x : X) (i : ℕ) (s : S) := f (x,i,s)

def execute (len : X → Run ℕ) (init : X → Run S) (f : X × ℕ × S → Run S) (x : X) :=
  Cost.bind (len x) fun m =>
  Cost.bind (init x) fun s => Cost.loop m (body f x) s

variable {len : X → Run ℕ} {init : X → Run S} {f : X × ℕ × S → Run S}

theorem checkedExecute (size : Checked Bit (fun x => keep x (len x)))
    (start : Checked Bit (fun x => keep x (init x)))
    (act : Checked Bit (fun z => keep z (f z))) :
    Checked Bit (fun x => keep x (execute len init f x)) := by
  have pre : Move Bit (fun v : ℕ × (X × ℕ) × S =>
      (v.2.1.2,v.2.1.1,v.1,v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × (X × ℕ × S) × S =>
      ((v.2.1.1,v.1),v.2.2)) := by certify_cost
  have tick := Checked.output (.input pre (.frame act)) post
  have go := checkedLoop (n := fun z : X × ℕ => z.2)
    (body := fun i x => body f x.1 i) (.snd .arg) tick
  exact .pipe size (.output (.pipe (checkedLeft start) go) (.split .fst .arg))

theorem loop_result (x : X) (m : ℕ) (s : S) (g : X × ℕ × S → S)
    (h : ∀ z, (f z).1 = g z) :
    (loop m (body f x) s).1 = sweep (fun i y => g (x,i,y)) s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [loop_succ]
    simp only [body,h,sweep,ih]

theorem loop_time {w : X → ℕ} (b : Poly w (fun x => (len x).1))
    (a : Poly (fun z : X × ℕ × S => w z.1) (fun z => (f z).2)) :
    Poly w (fun x => (loop (len x).1 (body f x) (init x).1).2) := by
  obtain ⟨c,d,eq⟩ := a
  have u : Poly w (fun x => c*(w x+1)^d) := ⟨c,d,fun _ => le_rfl⟩
  refine ((Poly.const w 1).add (b.mul (u.plus 2))).mono ?_
  intro x
  exact (loop_bound (n := (len x).1) (init := (init x).1) (body := body f x)
    (fun _ _ => True) trivial (fun i _ s _ => ⟨trivial,eq (x,i,s)⟩)).2

def Code.loop {w n : X → ℕ} {s : X → S} {g : X × ℕ × S → S}
    (count : Code w n) (size : Poly w n) (start : Code w s)
    (step : Code (fun z : X × ℕ × S => w z.1) g) :
    Code w (fun x => sweep (fun i y => g (x,i,y)) (s x) (n x)) where
  run := execute count.run start.run step.run
  checked := checkedExecute count.checked start.checked step.checked
  value x := by
    simp only [execute,Cost.bind,count.value,start.value]
    exact loop_result _ _ _ _ step.value
  time := by
    have bound : Poly w (fun x => (count.run x).1) := size.mono (fun x => (count.value x).le)
    have iter := loop_time (init := start.run) (len := count.run) bound step.time
    exact (count.time.add ((start.time.add iter).plus 1)).plus 1

end GMP.Near.Micro
