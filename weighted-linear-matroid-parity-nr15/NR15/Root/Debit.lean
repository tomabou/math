import NR15.Root.Spend

/-! The back-edge instruction pays for stack concatenation, releasing
the budget of the comparison leader it drops. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.World
open NR53 NR15.Run NR15.Run.Forest Finset Trail
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {k l u m n : ℕ} {r : Mem ℕ}
  {w : World} {g : Report} {p q : Option I} {f : Mem ℕ}

theorem Sound.splice (v : Sound t a e w r) (d : goal w ≠ 0) (y : (cell w).1 = true)
    (b : Endpoints w.2.1 k l) (h : size w.1.1 l ≤ size w.1.1 k)
    (u : Cell.Rep t a e (fib e r k) (w.1.2 k) p)
    (z : Cell.Rep t a e (fib e r l) (w.1.2 l) q) (j : Report.Valid t e p q g)
    (cap : (names e).card ≤ n) (f : Mem ℕ) :
    Sound t a e (World.splice w k l g) (redirect r l k) ∧
    reserve n f e (redirect r l k) (World.splice w k l g) +
      1 + (w.1.2 l).2.2.1 + f (lost (w.1.2 k) (w.1.2 l)) ≤
      reserve n f e r w + g.2.1 * ticks n := by
  have c := v.1.trail
  have deep := v.1.deep d
  have t : Sound t a e (World.splice w k l g) (redirect r l k) :=
    ⟨v.1.splice d y b h u z j,v.2.splice c d deep b g⟩
  refine ⟨t,?_⟩
  have x := t.eq n f
  have y₀ := v.eq n f
  have m := b.isRoot c deep
  have q := b.symm.isRoot c deep
  have p₁ := vault_weld m q (b.ne c deep) n f w.1 g
  have p₂ : size w.1.1 k + size w.1.1 l ≤ n := by
    rw [v.1.desk.size m,v.1.desk.size q,← card_union_of_disjoint (distinct (b.ne c deep))]
    have h : (names e).card = Fintype.card I := by
      rw [names,card_image_of_injective _ v.1.desk.injective,card_univ]
    rw [h] at cap
    exact (card_le_univ _).trans cap
  have p₃ := weldCredit (Forest.positive _ _) h p₂ (v.1.both d y b) (v.1.both d y b.symm)
    (v.2.both d deep b) (v.2.both d deep b.symm) f g
  have z₁ : level (World.splice w k l g) = level w-2+1 := fold_len ..
  have z₂ : todo (World.splice w k l g) = todo w := rfl
  have z₃ : (World.splice w k l g).1 = w.1.weld k l g := rfl
  have g₁ := idle_bound (World.splice w k l g)
  have g₂ := dead_bound (World.splice w k l g)
  rw [z₁,z₂,z₃] at x
  omega

theorem reserve_start (n : ℕ) (f : Mem ℕ) (e : I → ℕ) (r : Mem ℕ)
    (x : Desk) (z : Stack) :
    reserve n f e r (init x z) = vault n f e r x + 5*z.1 + 3 := by
  simp [reserve,idle,dead,goal,todo,level,init,fresh,Stack.zero]
  omega

end NR15.Root.DNS.World
