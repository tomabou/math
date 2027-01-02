import NR15.Flag.CapePath
/-! Exact lifetime cuts along a chain. Apart from its first slot,
each slot not transferred across the cut lost its top layer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

variable {y : Cabinet F} {p' : Level.Sound m y} {z : Slot y}
    {σ : Fin n → Fin m} {u : Log} {Z : Set (Fin n)}
    {e g : ℕ}
    (p₀ : Level.Sound n x) (p₁ : Level.Sound m y)
    (g₀ : Ordered.Growing n x 0)
    (a : Retained x y u σ Z)

theorem protected_by (p : Level.Sound n x) (g : Ordered.Growing n x 0)
    (h : keeps u (point p q)) (d : Child p q r)
    (v : keeps u (hub p q,bot q)) : kept p u r := by
  have b := in_core.mp (d.2 (home p r))
  refine ⟨by rw [d.1];omega,?_⟩
  rw [d.1,Nat.add_sub_cancel]
  exact ⟨vicinity p b (wide (depth p q) le_rfl),by rwa [spot_eq p b]⟩

include p₀ g₀ a
theorem guarded (h : keeps u (point p₀ q)) (d : Child p₀ q r) : kept p₀ u r := by
  apply protected_by p₀ g₀ h d
  have k : alive x u (hub p₀ q) (top q) :=
    ⟨belongs p₀ le_rfl (depth p₀ q),by rw [spot_eq p₀ (in_body.mp (home _ _))];exact h⟩
  have w := (alive.next p₀ g₀ a k (depth p₀ q) (belongs p₀ (depth p₀ q) le_rfl)).2
  rwa [spot_eq p₀ (in_core.mp (bottom _ _))] at w

theorem marked_top (h : kept p₀ u q) : keeps u (point p₀ q) := by
  have t := (alive.next p₀ g₀ a h.2 (Nat.sub_le ..) (belongs p₀ le_rfl (depth p₀ q))).2
  rw [spot_eq p₀ (in_body.mp (home _ _))] at t
  exact t

include p₁ in
theorem lower_kept (l : under p₀ q r) (h : kept p₀ u q) : kept p₀ u r := by
  obtain ⟨z,v⟩ := relocate p₀ p₁ g₀ a h
  have y := (v.slice p₀ p₁ g₀ a l.time).safe
  rwa [cell_here l] at y

def cut (p : Level.Sound n x) (u : Log) (q : Slot x) :=
  #( (cone p q).filter fun r => kept p u r )

omit p₀ g₀ a in
theorem bound_cut (p : Level.Sound n x) (u : Log) (q : Slot x) :
    cut p u q ≤ pos p q + 1 :=
  (card_le_card (filter_subset _ _)).trans_eq (count _ _)

include p₁
theorem along_kept (l : under p₀ q r) :
    kept p₀ u r ↔ pos p₀ r < cut p₀ u q := by
  constructor
  · intro b
    have w : cone p₀ r ⊆ (cone p₀ q).filter fun s => kept p₀ u s :=
      fun s m => mem_filter.mpr ⟨mem_cone.mpr (l.trans (mem_cone.mp m)),
        lower_kept p₀ p₁ g₀ a (mem_cone.mp m) b⟩
    exact (count _ _).symm.trans_le (card_le_card w)
  intro b
  by_contra! y
  have w : ((cone p₀ q).filter fun s => kept p₀ u s) ⊂ cone p₀ r := by
    refine ⟨fun s m => ?_,fun k => y (mem_filter.mp (k (mem_cone.mpr (.self _ _)))).2⟩
    obtain ⟨i,h⟩ := mem_filter.mp m
    have v := mem_cone.mp i
    refine mem_cone.mpr ((l.time_iff v).mp ?_)
    by_contra! t
    exact y (lower_kept p₀ p₁ g₀ a ((v.time_iff l).mp t.le) h)
  exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ ((card_lt_card w).trans_eq (count _ _)))) b

theorem lost (l : under p₀ q r) (u₀ : cut p₀ u q < pos p₀ r) : ¬keeps u (point p₀ r) := by
  intro b
  obtain ⟨s,e⟩ := line.exists_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) u₀)
  have := (along_kept p₀ p₁ g₀ a (l.trans e.under)).mp (guarded p₀ g₀ a b e.1)
  rw [e.next] at u₀
  omega

end NR15.Flag.Aux.Ridge

