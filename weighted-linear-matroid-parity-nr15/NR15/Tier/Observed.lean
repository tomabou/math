import NR15.Tier.OriginLift

/-! Full physical odd response, including the empty coordinate.
Reading just its exact price block produces the branch dictionary. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Origin
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags
variable {F I : Type} [Field F] [DecidableEq I]
  {p s : I → ℤ} {x y : Channel F I} {w b : ℤ}

def read (j : I) (x : Channel F I) : Option I → F :=
  cons (vac x) (response (coord F j) x)

def level (p : I → ℤ) (j : I) : Option I → ℤ := cons 0 (fun i => p j + p i)

theorem visible (e : Exposure p s w b x y) (j : I) :
    (∀ i, read j x i ≠ 0 → level p j i ≤ w) ∧
    read j y = Tier.layer F (level p j) w (read j x) := by
  have t (i : I) := ((e.cut_pair (priced_coord _ _ j)).cut_pair
    (priced_coord _ _ i)).scalar
  constructor
  · rintro (_|i) m
    · exact (e.scalar.1 m).1
    change p j + p i ≤ w
    have h := (t i).1 m
    omega
  funext i
  cases i with
  | none =>
    change vac y = if 0 = w then vac x else 0
    rw [e.scalar.2]
    split_ifs <;> first | rfl | omega
  | some i =>
    change vac (cut (coord F i) (cut (coord F j) y)) =
      if p j + p i = w then vac (cut (coord F i) (cut (coord F j) x)) else 0
    rw [(t i).2]
    split_ifs <;> first | rfl | omega

variable {n : ℕ}
  {p s : Fin n → ℤ} {h : Fin n → Pile F}
  {A : Matrix (Fin n) (Fin n) F}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)}
  {K L : Type} [DecidableEq L] {τ : Reprice.Task K n} {f : L → K}
  {T : Set H} {J : Finset L} {pay : L → ℤ}
  {Q : H → Tagged F (Fin n) L} {u : Fin n → Fin n → F} {a : Alt A}
  {owner : L → ↥T} {raw : ↥T → Finset L → Channel F (Fin n)}

def pushWord (a : Alt A) (u : Fin n → Fin n → F) (l : List (Fin n)) :=
  Wedge.push (extend u) ((matrixForm a).C (term F l))

theorem Physical.observed
    (g : Drain.Data A τ f pay R p s h P T)
    (w : Physical a τ f R T u Q) (v : Canonical Q P owner raw)
    (acc : Account Q T pay (owners R τ f))
    (k : ↥T) (J : Finset L) (inside : ∀ i ∈ J, owner i = k) :
    ∃ l, SourceWord τ f J l ∧
      (∀ i, read (R.hub k.val) (pushWord a u l) i ≠ 0 →
        level p (R.hub k.val) i ≤ ∑ j ∈ J, pay j) ∧
      read (R.hub k.val) (raw k J) =
        Tier.layer F (level p (R.hub k.val)) (∑ j ∈ J,pay j)
          (read (R.hub k.val) (pushWord a u l)) := by
  obtain ⟨d,b,x,t⟩ := v.local_on k J inside
  have use : Use Q T J d b x (raw k J) := by
    simpa using Use.take k.property t (.empty _)
  obtain ⟨l,r,c⟩ := w use
  have loc := (g.saved _).place (Real v.source t)
  rw [Front.no_contact loc (A := matrixForm D.form) (by
    intro i m j f
    rw [matrix_at]
    exact g.clean i j (Eq.trans m (Eq.symm f)))] at c
  have e := (((g.saved _).real g.odd).bound (Real v.source t)).1
  rw [c,(acc.price _ k.property t).2] at e
  exact ⟨l,r,visible e (R.hub k.val)⟩

end NR15.Tier.Origin
