import GMP.Panels.Survey
import GMP.Panels.Preserve
import GMP.Panels.Meter

/-!
# From a scalar survey to the geometric color impact

There is a unique correct impact on each feasible family. In the
split case it is absent. Knowing the affected color therefore never
requires storing an additional support set.
-/

namespace GMP.Panels.Commit

open GMP.Cost Colors Finset Dispatch

variable {R S : Type} {n d h : ℕ} {U : Finset (Fin n)}
  {u v : Front (Fin n)} {z : Sample} {L : Fin n → ℕ} {E : Option (Fin n)}
  {V : Board (Fin n)} {B : Board R} {name : Fin n → R}
  {g : Board.Copies V B name} {p : B.Path h}

theorem exists_mark (u : Front (Fin n)) (U : Finset (Fin n))
    (live : ∃ x ∈ U, u.keep x = true) : ∃ E, Board.Mark u U E := by
  obtain ⟨x,hx,kx⟩ := live
  by_cases same : ∀ a ∈ U, u.keep a = true → u.tint a = u.tint x
  · exact ⟨_,.single _ same⟩
  push Not at same
  obtain ⟨a,ha,ka,diff⟩ := same
  exact ⟨_,.several a x ha hx ka kx diff⟩

theorem exists_footprints (g : Board.Copies V B name) (p : B.Path h)
    (acc : V.Accurate u) : Nonempty (Board.Footprints g p u) := by
  have l (d : ℕ) : ∃ E, d ≤ h → Board.Mark u (g.siblings (p.pair d).1) E := by
    by_cases k : d ≤ h
    · obtain ⟨E,t⟩ := exists_mark _ _ (g.pending acc (p.possible d k))
      exact ⟨E,fun _ => t⟩
    · exact ⟨none,fun t => (k t).elim⟩
  have r (d : ℕ) : ∃ E, d ≤ h → Board.Mark u (g.siblings (p.pair d).2) E := by
    by_cases k : d ≤ h
    · obtain ⟨E,t⟩ := exists_mark _ _ (g.pending acc (p.possible d k).swap)
      exact ⟨E,fun _ => t⟩
    · exact ⟨none,fun t => (k t).elim⟩
  choose e he using l
  choose f hf using r
  exact ⟨e,f,he,hf⟩

/-- The single case names an actual pending list member. -/
inductive Sign (u : Front (Fin n)) (L : Fin n → ℕ) (d : ℕ) : Option (Fin n) → Sample → Prop where
  | skip : Sign u L d none many
  | fire (i : Fin n) (level : L i = d) (active : u.keep i = true) (c : ℕ) :
      Sign u L d (some (u.tint i)) (1,i.val,c)

theorem Poll.sign (poll : Poll u U z) (live : ∃ x ∈ U, u.keep x = true)
    (impact : Board.Mark u U E) (level : ∀ a ∈ U, L a = d) : Sign u L d E z := by
  cases poll with
  | empty off => obtain ⟨x,hx,kx⟩ := live; exact (off x hx kx).elim
  | one i m k same =>
    cases impact with
    | single D all =>
      rw [← all i m k]
      exact .fire i (level i m) k _
    | several a b f g ka kb diff =>
      exact (diff ((same a f ka).trans (same b g kb).symm)).elim
  | split a b f g ka kb diff =>
    cases impact with
    | single D all => exact (diff ((all a f ka).trans (all b g kb).symm)).elim
    | several => exact .skip

theorem Sign.preserve (sig : Sign u L d E z) (colors : v.tint = u.tint)
    (safe : ∀ a, L a = d → u.keep a = true → E = some (u.tint a) → v.keep a = true) :
    Sign v L d E z := by
  cases sig with
  | skip => exact .skip
  | fire i level active c =>
    rw [← colors]
    exact .fire _ level (safe i level active rfl) _

end GMP.Panels.Commit
