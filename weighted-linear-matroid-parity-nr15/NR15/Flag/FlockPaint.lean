import NR15.Flag.FlockCache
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

/-- For each axis the most recent still materialized root owns that row. -/
def holds (p : Level.Sound N x) (b : Slot x → ℕ) (a : Fin N) (q : Slot x) :=
  root p q ∧ a ∈ footprint p q (b q)
def owns (p : Level.Sound N x) (b : Slot x → ℕ) (a : Fin N) (q : Slot x) :=
  holds p b a q ∧ ∀ r, holds p b a r → ticket p r ≤ ticket p q

theorem owns.unique (h : owns p b a q) (g : owns p b a r) : q = r :=
  ticket_inj p ((g.2 q h.1).antisymm (h.2 r g.1))

theorem occupied (h : holds p b a q) : ∃ r, owns p b a r := by
  let C := univ.filter (holds p b a)
  have u (r) : r ∈ C ↔ holds p b a r := by simp [C]
  obtain ⟨r,k,d⟩ := exists_max_image C (ticket p) ⟨q,(u _).mpr h⟩
  exact ⟨r,(u _).mp k,fun w e => d w ((u _).mpr e)⟩

def paint (p : Level.Sound N x) (b : Slot x → ℕ) (Y : Slot x → Fin N → Fin N → F) (a : Fin N) :=
  if h : ∃ r, owns p b a r then Y h.choose a else axis F a

theorem owner (h : owns p b a q) (Y : Slot x → Fin N → Fin N → F) :
    paint p b Y a = Y q a := by
  have u : ∃ q, owns p b a q := ⟨q,h⟩
  rw [paint,dif_pos u,u.choose_spec.unique h]

theorem bare (h : ∀ q, ¬ holds p b a q) (Y : Slot x → Fin N → Fin N → F) :
    paint p b Y a = axis F a := by
  rw [paint,dif_neg (by rintro ⟨q,g⟩;exact h _ g.1)]

theorem paint_congr (u : ∀ q, holds p b a q ↔ holds p b' a q)
    (v : ∀ q, holds p b a q → Y q a = Y' q a) :
    paint p b Y a = paint p b' Y' a := by
  by_cases g : ∃ q, holds p b a q
  · obtain ⟨q,h⟩ := g
    obtain ⟨r,c⟩ := occupied h
    have e : owns p b' a r := ⟨(u _).mp c.1,fun t d => c.2 t ((u t).mpr d)⟩
    rw [owner c,owner e,v r c.1]
  push Not at g
  rw [bare g,bare (fun q e => g q ((u _).mpr e))]

def front (p : Level.Sound N x) (b : Slot x → ℕ) (n : ℕ) (q : Slot x) :=
  if ticket p q < n then pos p q+1 else b q
def roll (p : Level.Sound N x) (Y W : Slot x → Fin N → Fin N → F) (n : ℕ) (q : Slot x) :=
  if ticket p q < n then Y q else W q
def imageAt (p : Level.Sound N x) (b : Slot x → ℕ)
    (Y W : Slot x → Fin N → Fin N → F) (n : ℕ) :=
  paint p (front p b n) (roll p Y W n)
def settled (p : Level.Sound N x) (Y : Slot x → Fin N → Fin N → F) (n : ℕ) :=
  paint p (front p (fun _ => 0) n) Y

theorem before (i : ticket p r < n) : front p b n r = pos p r+1 := if_pos i
theorem after (i : n ≤ ticket p r) : front p b n r = b r := if_neg i.not_gt

theorem Cache.limit (g : Cache p b) (n : ℕ) (q : Slot x) : front p b n q ≤ pos p q+1 := by
  unfold front
  split
  · rfl
  exact g.bound q

theorem claimed : holds p (front p (fun _ => 0) n) a r ↔ reached p r n ∧ a ∈ Body p r := by
  unfold holds reached front
  split <;> simp_all

theorem settled_empty (h : ∀ r, reached p r n → a ∉ Body p r)
    (Y : Slot x → Fin N → Fin N → F) : settled p Y n a = axis F a :=
  bare (fun r t => h r (claimed.mp t).1 (claimed.mp t).2) Y

theorem settled_top (h : reached p r n) (u : a ∈ Body p r)
    (v : ∀ z, reached p z n → a ∈ Body p z → ticket p z ≤ ticket p r)
    (Y : Slot x → Fin N → Fin N → F) : settled p Y n a = Y r a :=
  owner ⟨claimed.mpr ⟨h,u⟩,fun z t => v z (claimed.mp t).1 (claimed.mp t).2⟩ Y

theorem step (h : root p q) (u : a ∈ Body p q)
    (Y : Slot x → Fin N → Fin N → F) :
    settled p Y (ticket p q + 1) a = Y q a :=
  settled_top ⟨h,Nat.lt_succ_self _⟩ u (fun _ c _ => Nat.le_of_lt_succ c.2) Y

theorem limits (u : ticket p r ≠ n) :
    ticket p r < n+1 ↔ ticket p r < n := by omega

theorem unchanged (v : ∀ q, root p q → ticket p q = n → a ∉ Body p q) :
    settled p Y (n+1) a = settled p Y n a := by
  apply paint_congr _ (fun _ _ => rfl)
  intro q
  rw [claimed,claimed,reached,reached]
  by_cases e : ticket p q = n
  · exact ⟨fun g => (v q g.1.1 e g.2).elim,fun g => (v q g.1.1 e g.2).elim⟩
  rw [limits e]

end Flock
end NR15.Flag.Aux.Ridge
