import GMP.Near.Geo.Store

/-!
# Charged loops over an owned table

The number of iterations may be much larger than the polylogarithmic
work per iteration. In that case the bound displays the count
separately.
-/

namespace GMP.Near.Geo.Edit

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Micro GMP.Near.Fixed

variable {X Y S : Type} {w n : X → ℕ} {f g : X × S → S}
    {step : (X × ℕ) × S → S}

def cast (p : Edit w f) (eq : ∀ z, f z = g z) : Edit w g :=
  ⟨p.run,p.checked,fun z => (p.value z).trans (eq _),p.time⟩

def pipe (p : Edit w f) (q : Edit w g) :
    Edit w (fun z => g (z.1,f z)) where
  run z := Cost.bind (p.run z) (fun y => q.run (z.1,y))
  checked := .pipe p.checked q.checked
  value z := by rw [Cost.bind_val,q.value,p.value]
  time := (p.time.add (q.time.change (fun z : X × S => (z.1,(p.run z).1)) (fun _ => le_rfl))).plus 1

def acted (c : Code w n) (p : Edit (fun z : X × ℕ => w z.1) step) (z : X × S) :=
  Cost.bind (c.run z.1) fun m => Cost.loop m (fun i y => p.run ((z.1,i),y)) z.2

theorem checkedActed (c : Code w n) (p : Edit (fun z : X × ℕ => w z.1) step) :
    Checked Bit (fun z => keep z.1 (acted c p z)) := by
  have pre : Move Bit (fun v : ℕ × (X × ℕ) × S =>
      (v.2.1.2,(v.2.1.1,v.1),v.2.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × (X × ℕ) × S =>
      ((v.2.1.1,v.1),v.2.2)) := by certify_cost
  have it := Checked.output (.input pre (.frame p.checked)) post
  exact .pipe (checkedLeft c.checked) (checkedDynamic
    (body := fun x i y => p.run ((x,i),y)) it)

theorem acted_eq (c : Code w n) (p : Edit (fun z : X × ℕ => w z.1) step) (z : X × S) :
    (acted c p z).1 = sweep (fun i y => step ((z.1,i),y)) z.2 (n z.1) := by
  rw [acted,Cost.bind_val,c.value]
  induction n z.1 with
  | zero => rfl
  | succ m ih =>
    rw [loop_succ]
    simp only [sweep,ih,p.value]

theorem acted_price (c : Code w n) (p : Edit (fun z : X × ℕ => w z.1) step) :
    ∃ B, Poly w B ∧ ∀ z, (acted c p z).2 ≤ B z.1*(n z.1+1) := by
  obtain ⟨A,d,bound⟩ := p.time
  let P x := A*(w x+1)^d
  have good : Poly w P := ⟨A,d,fun _ => le_rfl⟩
  refine ⟨_,(c.time.add good).plus 4,?_⟩
  intro z
  have price := (loop_bound (n := n z.1) (init := z.2)
    (body := fun i y => p.run ((z.1,i),y)) (c := P z.1)
    (fun _ _ => True) trivial (fun i _ y _ => ⟨trivial,bound ((z.1,i),y)⟩)).2
  rw [acted,Cost.bind_cost,c.value,Nat.mul_succ,Nat.mul_comm _ (n z.1)]
  have h := Nat.mul_le_mul_left (n z.1) (show P z.1+2 ≤ (c.run z.1).2+P z.1+4 by omega)
  omega

def loop (c : Code w n) (small : Poly w n) (p : Edit (fun z : X × ℕ => w z.1) step) :
    Edit w (fun z => sweep (fun i y => step ((z.1,i),y)) z.2 (n z.1)) where
  run := acted c p
  checked := checkedActed c p
  value := acted_eq c p
  time := by
    obtain ⟨_,price,h⟩ := acted_price c p
    exact ((price.mul (small.plus 1)).change Prod.fst (fun _ => le_rfl)).mono h

end GMP.Near.Geo.Edit
