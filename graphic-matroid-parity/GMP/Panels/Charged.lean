import GMP.Panels.CheckedMixed

/-!
# Cost and decision of an inspection at either parity
-/

namespace GMP.Panels.Short

open GMP.Cost Dispatch Colors

variable {S : Type} {n : ℕ} {B : Board (Fin n)}
  {M : Account S} {L : Guide B} {u : Front (Fin n)} {i j : Fin n}
  {w : ℕ} {q : Directory S} {H : Tools S} {s : S}

theorem Decision.extend {c : ℕ} {r z : Run (S × Alert)}
    (h : Decision M L u i j s r c)
    (same : z.1 = r.1) (work : z.2 + c ≤ r.2 + w) :
    Decision M L u i j s z w := by
  unfold Decision Charge
  rw [same]
  exact ⟨h.1.pad work,h.2⟩

theorem Shape.route {tag : ℕ × ℕ} (h : Shape M L u i j w q H tag)
    (valid : M.valid s) (acc : B.Accurate u) (same : B.level i = B.level j) :
    Decision M L u i j s (Short.route q H (keys B i j,s,tag)) (5*w+48) := by
  have diff (r : u.Request i j) : (keys B i j).2.1 ≠ (keys B i j).2.2 :=
    fun e => r.2.2 (congrArg u.tint (Fin.ext e))
  cases h with
  | one eq test =>
    subst j
    simp [Short.route,Cost.eq,branch,show (keys B i i).2.1 = (keys B i i).2.2 from rfl]
    exact (test.trySingle valid).extend rfl (by omega)
  | hidden eq test =>
    subst j
    simp [Short.route,Cost.eq,branch,show (keys B i i).2.1 = (keys B i i).2.2 from rfl]
    exact (test.tryOne valid).extend rfl (by omega)
  | regular req test =>
    simp [Short.route,Cost.eq,branch,diff req]
    exact (test.singles valid acc req).extend rfl (by omega)
  | privatePair req test =>
    simp [Short.route,Cost.eq,branch,diff req]
    exact (test.tryTwo valid acc req same).extend rfl (by omega)
  | forward flag req test =>
    cases flag <;>
      simp [Short.route,Cost.eq,branch,diff req,Cost.bind] <;>
      exact (test.privateFirst valid acc req same).extend rfl (by omega)
  | backward flag req test =>
    cases flag <;>
      simp [Short.route,Cost.eq,branch,diff req,Cost.bind] <;>
      exact (test.inverse valid acc req same).extend rfl (by omega)

theorem odd_paid (acc : B.Accurate u) (same : B.level i = B.level j)
    (law : let z := H.kind.run (s,keys B i j)
      Charge M s z w ∧ Shape M L u i j w q H z.1.2) :
    Decision M L u i j s (odd q H (s,keys B i j)) (6*w+49) := by
  obtain ⟨charge,shape⟩ := law
  have dec := shape.route charge.valid acc same
  exact Decision.chain charge dec rfl (by simp only [odd,frame,Cost.bind,Prod.mk.eta]; omega)

end GMP.Panels.Short
