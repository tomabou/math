import GMP.Quick.Install

/-! # The complete predecessor directory -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}

variable {C : ℕ}

def scratch (q : ℕ × ℕ) :=
  Cost.bind (Cost.mul q.2 96) fun u =>
  Cost.bind (Cost.mul u q.2) fun v =>
  Cost.bind (Cost.mul v q.1) Sparse.reserve

def load (k : Key) : Run Sparse :=
  Cost.bind (scratch k.1) fun base =>
  Cost.bind (Cost.size k.2) fun count =>
    loop count (stamp k) base

theorem scratch_checked : Checked Bit scratch := by
  certify_cost [Sparse.reserve_checked (F := Bit)]

attribute [local irreducible] Cost.loop stamp

theorem populate : Checked Bit (fun z : (Key × Sparse) × ℕ =>
    keep z.1.1 (loop z.2 (stamp z.1.1) z.1.2)) := by
  refine checkedDynamic (E := Key) (S := Sparse) (body := stamp) ?_
  have mv : Move Bit (fun z : ℕ × (Key × ℕ) × Sparse =>
    (z.2.1.2,z.1,z.2.1.1,z.2.2)) := by certify_cost
  have back : Move Bit (fun z : ℕ × Key × Sparse =>
    ((z.2.1,z.1),z.2.2)) := by certify_cost
  exact .input mv (.output (.frame stamp_checked) back)

theorem load_checked : Checked Bit (fun k : Key => keep k (load k)) := by
  have step : Checked Bit (fun z : Key × Sparse => keep z.1
      (Cost.bind (Cost.size z.1.2) fun count => loop count (stamp z.1) z.2)) := by
    apply letKeep
    · certify_cost
    exact populate
  exact .invoke (.pair .index .index) (.fst .arg) scratch_checked step

theorem scratch_eq (R L : ℕ) :
    scratch (R,L+1) = (blank (cover 96 R L),12) := rfl

theorem load_spec (fee : Inscribe C) (h : Translates L f p)
    (pos : 0 < R) (fits : L+1 ≤ R^96) :
    let z := load ((R,L+1),p)
    Built p 96 R L p.size z.1 ∧ z.2 ≤ 16+p.size*(C*(R+1)+4) := by
  obtain ⟨ok,pay⟩ := loop_bound (n := p.size) (body := stamp ((R,L+1),p))
    (Built p 96 R L) (bootstrap h _ _) (fun _ hi _ => stamp_spec fee h pos fits hi)
  simp only [load,Cost.bind,Cost.size,scratch_eq]
  rw [Nat.add_assoc _ 2 2,show (2:ℕ)+2 = 4 by rfl] at pay
  exact ⟨ok,by omega⟩

end GMP.Tour.Quick
