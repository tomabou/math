import FastLDMI.Window.Boundary

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D E : Data V K} {s : State V K} {M : Model D}
  {i j k y t : V} {a b : Option V} {m n : ℕ}
  {f : V → K} {P : Finset V} {T : V → Finset V}

namespace Trace
variable {z : Trace V}

theorem read_sum (z : Trace V) (E : Data V K) (f g : V → K) (t : V) :
    (∑ i, z.read E f i t * g i) =
      (if z.on t then g t else 0) + f t * (if z.on (E.hub t) then g (E.hub t) else 0) := by
  have e (i : V) : z.read E f i t * g i =
      (if i = t then (if z.on i then g i else 0) else 0) +
        if i = E.hub t then f t * (if z.on i then g i else 0) else 0 := by
    unfold read; split_ifs <;> ring
  simp only [e,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

namespace Opens
variable (p : z.Opens E D f)
include p

omit [Fintype V] in
theorem no_move (u : z.on i) : f i = 0 := by by_contra h; exact (p.shear _ h).2 u

omit [Fintype V] in
theorem lead (u : z.on i) : z.read E f i i = 1 := by simp [read,u,p.no_move u]

omit [Fintype V] in
theorem partner (u : z.on i) (e : E.hub y = E.hub i) (b : ¬ z.on y) :
    z.read E f i y = f y := by
  have n : i ≠ y := fun g => b (g ▸ u)
  by_cases a : f y = 0
  · simp [read,n,a]
  simp [read,u,n,e,p.single _ _ u e a]

omit [Fintype V] in
theorem apart (u : z.on i) (e : E.hub y = E.hub i)
    (b : z.on y → y = i) (n : j ≠ i) : z.read E f j y = 0 := by
  by_cases v : z.on j
  · have t : j ≠ y := fun k => n (k.trans (b (k ▸ v)))
    by_cases a : f y = 0
    · simp [read,t,a]
    simp [read,t,e,p.single _ _ u e a,n]
  simp [read,v]

theorem passive (u : z.on i) (e : E.hub y = E.hub i)
    (b : ¬ z.on y) (t : V) :
    (∑ j, z.read E f j t * z.edge E j y) = E.B t y + f t * E.B (E.hub t) y := by
  have w (r : V) : (if z.on r then z.edge E r y else 0) = E.B r y := by
    by_cases q : z.on r
    · simp [edge,q,b]
    simp [q,p.quiet i _ _ u e q b]
  rw [read_sum z E f (fun j => z.edge E j y) t,w,w]

theorem factor_eq (u : z.on i) (e : E.hub y = E.hub i)
    (b : z.on y → y = i) (r : E.hub t ≠ E.hub i) :
    D.B t y = (∑ j, z.read E f j t * z.edge E j y) + D.B t i * z.read E f i y := by
  by_cases v : z.on y
  · obtain rfl := b v
    simp [edge,v,p.lead u]
  rw [p.partner u e v,p.passive u e v,p.factor _ _ (by rw [e]; exact r)]
  by_cases g : f y = 0
  · rw [g,mul_zero,mul_zero]
  rw [e,p.single _ _ u e g]

end Opens

end Trace

end
end FastLDMI.Gliding
