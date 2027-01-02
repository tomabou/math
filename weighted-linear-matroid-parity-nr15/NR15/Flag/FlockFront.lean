import NR15.Flag.FlockPaint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

open NR53.Skew
variable {b b' : Slot x → ℕ} {Y Y' W W' : Slot x → Fin N → Fin N → F}


theorem preserves (p : Level.Sound N x) (i : ∀ r, reached p r n → Y r = Y' r) :
    settled p Y n = settled p Y' n :=
  funext fun _ => paint_congr (fun _ => Iff.rfl) (fun q t => congrFun (i q (claimed.mp t).1) _)

theorem image_congr (p : Level.Sound N x) (b : Slot x → ℕ)
    (i : ∀ r, reached p r n → Y r = Y' r) :
    imageAt p b Y W n = imageAt p b Y' W n := by
  ext a : 1
  apply paint_congr (fun _ => Iff.rfl)
  intro q t
  by_cases m : ticket p q < n
  · simp only [roll,if_pos m,i q ⟨t.1,m⟩]
  simp only [roll,if_neg m]

theorem unowned (g : Cache p b)
    (v : ∀ q, root p q → ticket p q = n → a ∉ Body p q) :
    imageAt p b Y W (n+1) a = imageAt p b Y W n a := by
  have d (q) (m : holds p (front p b (n+1)) a q ∨ holds p (front p b n) a q) :
      ticket p q ≠ n := by
    intro t
    rcases m with m|m <;> exact v _ m.1 t (foot_sub (g.limit _ _) m.2)
  apply paint_congr
  · intro q
    constructor
    · intro m
      simpa only [holds,front,limits (d q (.inl m))] using m
    · intro m
      simpa only [holds,front,limits (d q (.inr m))] using m
  intro q m
  simp only [roll,limits (d q (.inl m))]

variable (g : Cache p b) (v : root p q)
include g v

theorem no_later (u : a ∈ Body p q) (f : b q < pos p q+1) (w : root p r)
    (d : ticket p q < ticket p r) : a ∉ footprint p r (b r) :=
  fun h => f.ne (g.stays w v d h u)

theorem beforehand (u : a ∈ Body p q) (f : b q < pos p q+1) :
    imageAt p b Y W (ticket p q) a =
      if a ∈ footprint p q (b q) then W q a else settled p Y (ticket p q) a := by
  split
  · rename_i z
    have m : owns p (front p b (ticket p q)) a q := by
      refine ⟨⟨v,by rwa [after le_rfl]⟩,?_⟩
      intro r h
      by_contra! k
      exact no_later g v u f h.1 k (by rw [← after k.le (b:=b)];exact h.2)
    rw [imageAt,owner m,roll,if_neg (lt_irrefl _)]
  rename_i z
  have d (r) (h : holds p (front p b (ticket p q)) a r) : ticket p r < ticket p q := by
    rw [holds] at h
    by_contra! k
    rw [after k] at h
    rcases k.lt_or_eq with k|k
    · exact no_later g v u f h.1 k h.2
    rw [← ticket_inj p k] at h
    exact z h.2
  apply paint_congr
  · intro r
    rw [claimed]
    constructor
    · intro t
      have e := d r t
      exact ⟨⟨t.1,e⟩,by rw [holds,before e,filled] at t;exact t.2⟩
    rintro ⟨⟨c,e⟩,h⟩
    exact ⟨c,by rwa [before e,filled]⟩
  intro r h
  rw [roll,if_pos (d r h)]

theorem afterward (u : a ∈ Body p q) (f : b q < pos p q+1) :
    imageAt p b Y W (ticket p q+1) a = Y q a := by
  have m : owns p (front p b (ticket p q+1)) a q := by
    refine ⟨⟨v,by rwa [before (Nat.lt_succ_self _),filled]⟩,?_⟩
    intro r h
    by_contra! k
    exact no_later g v u f h.1 k (by
      rw [← after (n:=ticket p q+1) k (b:=b)];exact h.2)
  rw [imageAt,owner m,roll,if_pos (Nat.lt_succ_self _)]

omit g v in
theorem full_at (f : b q = pos p q+1) (l : W q = Y q) :
    imageAt p b Y W (ticket p q+1) = imageAt p b Y W (ticket p q) := by
  have u : front p b (ticket p q+1) = front p b (ticket p q) := by
    ext r
    by_cases e : ticket p r = ticket p q
    · rw [ticket_inj p e,before (Nat.lt_succ_self _),after le_rfl,f]
    simp only [front,limits e]
  have t : roll p Y W (ticket p q+1) = roll p Y W (ticket p q) := by
    ext r : 1
    by_cases e : ticket p r = ticket p q
    · rw [ticket_inj p e,roll,roll,if_pos (Nat.lt_succ_self _),if_neg (lt_irrefl _),l]
    simp only [roll,limits e]
  rw [imageAt,imageAt,u,t]

end Flock
end NR15.Flag.Aux.Ridge
