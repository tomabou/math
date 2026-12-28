import GMP.Panels.Positions

/-!
# Realized positions below a moving boundary

The realized chain and the unprocessed part of the original
chain agree on their common minor. Each update changes a single
pair at the boundary. The two endpoints are kept in the buffer
by their global names throughout.
-/

namespace GMP.Panels.Commit

open GMP.Cost UMP.Root

variable {S R : Type} {n h i : ℕ} {V : Board (Fin n)} {B : Board R}
  {N : Names n R} {b : Book} {order : Order n}
  {p s t : Positions (Fin n)}

def through (N : Names n R) (s : Positions (Fin n)) (i : ℕ) : Positions R :=
  fun d => if d ≤ i then both N.actual (s d) else both N.unit (s d)

def full (f : Fin n → R) (s : Positions (Fin n)) : Positions R :=
  fun i => both f (s i)

structure Corridor (N : Names n R) (B : Board R) (h : ℕ) (b : Book) (order : Order n)
    (p : Positions (Fin n)) (i : ℕ) (s : Positions (Fin n)) : Prop where
  track : Track B h (through N s i)
  roots : s 0 = p 0
  below : ∀ d, 0 < d → d ≤ i → Partners b order (p d) (s d)
  above : ∀ d, i < d → s d = p d

namespace Corridor

variable (c : Corridor N B h b order p i s)

theorem start (q : V.Path h) (k : Board.Restriction V B N.unit)
    (origins : ∀ x, V.level x = 0 → V.source x = true → N.actual x = N.unit x) :
    Corridor N B h b order q.pair 0 q.pair := by
  have old : Track B h (full N.unit q.pair) := by
    obtain ⟨l,r,a,b,ne⟩ := q.source
    exact ⟨⟨(k.levels _).symm.trans l,(k.levels _).symm.trans r,
      (k.source _).symm.trans a,(k.source _).symm.trans b,k.injective.ne ne⟩,
      fun d hd => k.cross.mp (q.minor d hd)⟩
  refine ⟨old.congr ?_,rfl,fun _ hd h₀ => (Nat.not_lt_of_le h₀ hd).elim,fun _ _ => rfl⟩
  intro d _
  by_cases e : d = 0
  · subst d
    obtain ⟨l,r,a,b,_⟩ := q.source
    simp [through,both,full,origins _ l a,origins _ r b]
  · exact ite_eq_right (by omega)

theorem after (c : Corridor N B h b order p h s) : Track B h (full N.actual s) :=
  c.track.congr fun _ le => (ite_eq_left le).symm

include c

theorem joint (below : i < h) :
    Joint B.A h (i+1) (both N.actual (s i)) (both N.unit (p (i+1)))
      (both N.unit (p (higher h (i+1)))) := by
  have hr : i < higher h (i+1) := Nat.lt_of_succ_le (upper_ge _ _)
  have result := c.track.joint below
  simpa only [through,le_refl,ite_true,Nat.not_succ_le_self,ite_false,
    not_le_of_gt hr,c.above _ (Nat.lt_succ_self i),c.above _ hr] using result

theorem next {z : Pair (Fin n)} (good : Partners b order (p (i+1)) z)
    (joint : Joint B.A h (i+1) (both N.actual (s i)) (both N.actual z)
      (both N.unit (p (higher h (i+1))))) :
    Corridor N B h b order p (i+1) (Function.update s (i+1) z) := by
  refine ⟨c.track.edit (i := i) ?_ ?_,by simp [c.roots],?_,?_⟩
  · intro d diff
    have eq : d ≤ i+1 ↔ d ≤ i := by omega
    simp only [through,eq,Function.update_of_ne diff]
  · have hr : i < higher h (i+1) := Nat.lt_of_succ_le (upper_ge _ _)
    simpa only [through,le_refl,ite_true,not_le_of_gt hr,ite_false,c.above _ hr,
      Function.update_self] using joint
  · intro d pos lim
    by_cases e : d = i+1
    · subst d
      simpa only [Function.update_self] using good
    · rw [Function.update_of_ne e]
      exact c.below d pos (by omega)
  · intro d up
    rw [Function.update_of_ne up.ne']
    exact c.above d (by omega)

end Corridor

/-- Only the original pairs at the two upper levels are ever queried.
The lower pair is the already realized result of the previous level. -/
def ReadsPath (E : Staged S) (F : Funds S) (N : Names n R) (B : Board R)
    (h : ℕ) (b : Book) (order : Order n) (p : Positions (Fin n)) : Prop :=
  ∀ i, i < h → ∀ l, Joint B.A h (i+1) (both N.actual l) (both N.unit (p (i+1)))
    (both N.unit (p (higher h (i+1)))) →
    PairAccess E F N B h (i+1) b order l (p (i+1)) (p (higher h (i+1)))

end GMP.Panels.Commit
