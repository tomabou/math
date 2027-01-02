import NR15.Frost.Push

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Frost

open NR53 NR53.Front Skew Skew.Hubs Wedge Phys
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR15.Tide NR15.Ridge
variable {F : Type} [Field F] [DecidableEq F] {n k l m : ℕ}
  {U H Y : Type} [Fintype U] [Fintype H] {B : Family F (Fin n) U} {A : Hubs B H}
  {P : H → FamilyOut F (Fin n)} {q : Fin n → Y}
  {z z' : Cabinet F} {f : Mem Bool} {i j : Fin n}
  {ι : Type*} {price : ι → ℝ}
open Matrix
variable {X : Type} {τ : Reprice.Task X n} {R T : ℕ} {v v' : Grid F}
  {r : NR53.Repair.Actual.Middle.Layer F n} {e : NR53.Repair.Actual.Middle.Segment} {x : Fin n → F}
  {K C D G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {a c : Deck F n} {b : ℕ} {d t o : ℕ} {u y : Fin n → F} {i₀ : Fin n}
  {p s : Fin n → ℤ} {L : Set (Fin n)} {h h' : Fin n → Pile F} {P₀ : FamilyOut F (Fin n)}
  {l₀ : List (Cabinet F)}

open Classical
variable {ρ ρ' : Fin n → ℕ} {g g' : Fin n → Fin n} {i' j' : Fin n}
  {Q : Matrix (Fin n) (Fin n) F} {D₀ : Plate F n}
  {u₀ u₁ : Fin n → Fin n → F}
  {w : Look A z P}

variable {act : Fin n → Prop}

def Apply (b : ℕ) (c : Deck F n) (act : Fin n → Prop) (ρ : Fin n → ℕ)
    (v : Grid F) (ρ' : Fin n → ℕ) (v' : Grid F) :=
  ∀ i, if act i ∧ ρ i = high c i then
    ρ' i = ρ i - 1 ∧
      (i.val < b → ∀ k, c.pin k = c.pin i → v' i.val k.val = undo v c.pole (c.pin i) i k)
    else ρ' i = ρ i ∧ ∀ k, v' i.val k = v i.val k

theorem Adjust.pop (r : Adjust a c act) (e : Frozen b c.pole c.pin ρ v)
    (t : Apply b c act ρ v ρ' v') :
    Frozen b a.pole a.pin ρ' v' := by
  intro i
  by_cases f : act i
  · obtain ⟨a₁,a₂⟩ := r.child f
    have p (k) (u : a.pin k = a.pin i) := (r.fixed _ _ (r.inside _ _ u)).mpr f
    have h (k) (u : a.pin k = a.pin i) : Equal (back c.pole k) (a.pole k) := by
      have l := (r.up k (p k u)).prev
      exact ⟨l.height.symm,fun j g => (l.cells _ (by rwa [l.height])).symm⟩
    have u₀ := e i
    generalize hh : c.pole = poles at u₀
    cases u₀ with
    | leaf y =>
      subst poles
      exact False.elim ((Nat.ne_of_gt (r.up i f).pos) (y i rfl).1)
    | warm top kids =>
      subst poles
      have m := kids i rfl
      rw [a₂,a₁] at m
      have q (k) (x : a.pin k = a.pin i) : ρ' k = ρ k ∧ ∀ j, v' k.val j = v k.val j := by
        have w := t k
        rw [if_neg (fun b => (Nat.ne_of_lt (top k (r.inside _ _ x))) b.2)] at w
        exact w
      exact m.reuse h (fun k u => (q k u).1.symm)
        (fun k u _ j _ => (q k u).2 j.val |>.symm)
    | cold top s kids =>
      subst poles
      have m := kids i rfl
      rw [a₂,a₁] at m
      have q (k) (x : a.pin k = a.pin i) : ρ' k = ρ k - 1 ∧ (k.val < b → ∀ j, c.pin j = c.pin k → v' k.val j.val = undo v c.pole (c.pin k) k j) := by
        have w := t k
        rw [if_pos ⟨p k x,(top k (r.inside _ _ x)).2⟩] at w
        exact w
      refine m.reuse h (fun k u => (q k u).1.symm) ?_
      intro k u z j l
      rw [s.next k (r.inside _ _ u) z j (r.inside _ _ l),
        (q k u).2 z j (r.inside _ _ (l.trans u.symm)),r.inside _ _ u]
  have h (k) (l : a.pin k = a.pin i) : ¬act k := mt (r.fixed _ _ (r.inside _ _ l)).mp f
  have q (k) (l : a.pin k = a.pin i) : ρ' k = ρ k ∧ ∀ j, v' k.val j = v k.val j := by
    have v := t k
    rw [if_neg (fun b => h k l b.1)] at v
    exact v
  have y := e i
  rw [r.idle f,(r.off _ f).1] at y
  refine y.reuse ?_ (fun k u => (q k u).1.symm)
    (fun k u _ j _ => ((q k u).2 j.val).symm)
  intro k x
  have u := (r.off _ (h k x)).2
  exact ⟨congrArg Prod.fst u,fun o _ => congrArg (fun a => a.2 o) u⟩


end NR15.Frost
