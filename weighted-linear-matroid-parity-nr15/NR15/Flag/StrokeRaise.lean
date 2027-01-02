import NR15.Flag.StrokeGate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open Finset NR53 NR53.Branched NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Front
open scoped Classical
variable {I : Type} {M t k : ℕ} {X Y : I → I → ℤ → Prop}
    {u : I → ℕ} {i j : I} {q : ℤ}

variable {F : Type} [Field F] [DecidableEq F] {r p n h h' : ℕ} {A : Mat F r p}
    {w : Fin p → ℤ} {J K : Selection p} {S S₀ T : Selection r}
    {L : Prices r h} {L' : Prices r h'}
    {X₀ : ↥S → ↥S → ℤ → Prop} {z : ↥S → ℕ}
    {i₀ j₀ : ↥S} {M₀ : ℕ} {y : ↥S → Bool × ℤ}

open NR53.Branched.Restart
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {a : Reprice.Task (Ordinary.Name p S₀) n}
    {x : Depot F} {s : S ⊆ S₀} {d₁ d₂ : ↥S₀} {m : Fin n}
    {b : Mem ℕ} {live : Mem Bool} {C : Finset (Fin n)}

def refresh (a : Reprice.Task (Ordinary.Name p S₀) n) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)) (x : Depot F) :=
  replaceTips R P (dummyRow a) (evalAt n x.1.1.2) (Front.paint n (Branched.start x 0).1.1)

def uplift (S : Selection r) (b : Mem ℕ) (i : ↥S) := b i.val.val

def sign (S : Selection r) (live : Mem Bool) :=
  ∀ i : Fin r, live i.val = true ↔ i ∈ S

theorem extend (z : ↥S → ℕ) : ∃ b, uplift S b = z := by
  let f : ↥S → ℕ := fun i => i.val.val
  have h : Function.Injective f := fun _ _ e => Subtype.ext (Fin.ext e)
  exact ⟨Function.extend f z (fun _ => 0),funext fun i => h.extend_apply _ _ _⟩

theorem refresh_pays {x' : Depot F} :
    pays a R (refresh a R P x') C q ↔ pays a R P C q := replace_payable _

namespace Mounted
open Ordinary
variable (v : Mounted a s x R P)


include v

theorem added (b : Mem ℕ) (live : Mem Bool) (i : Fin n) :
    (Branched.increase x r live b).1.1.2 i.val =
      x.1.1.2 i.val + 2*(adds x.1.1.1.1.1 r live x.1.2 b i.val:ℤ) := by
  have h : i.val < x.1.1.1.1.1 := by rw [v.length];exact i.isLt
  simp only [Branched.increase,raised,tab_in _ _ h]

variable (active : sign S live)
include active

theorem none (j : Fin n) (e : ∀ i, unit a s i ≠ j) : adds x.1.1.1.1.1 r live x.1.2 b j.val = 0 := by
  rw [adds,v.length,tab_in _ _ j.isLt,totalN]
  apply sum_eq_zero
  intro i _
  split
  next q =>
    simp only [Bool.and_eq_true] at q
    obtain ⟨p,z⟩ := q
    let a₀ := (⟨i,(active i).mp p⟩ : ↥S)
    exact (e a₀ (Fin.ext ((v.slot a₀).symm.trans (of_decide_eq_true z)))).elim
  rfl

theorem extra (i : ↥S) : adds x.1.1.1.1.1 r live x.1.2 b (unit a s i).val = b i.val.val := by
  rw [adds,v.length,tab_in _ _ (unit a s i).isLt,totalN,sum_eq_single i.val]
  · simp [v.slot i,(active _).mpr i.property]
  · intro j _ u
    split
    next q =>
      simp only [Bool.and_eq_true] at q
      obtain ⟨p,z⟩ := q
      let a₀ := (⟨j,(active j).mp p⟩ : ↥S)
      have e' : unit a s a₀ = unit a s i :=
        Fin.ext ((v.slot a₀).symm.trans (of_decide_eq_true z))
      exact (u (congrArg Subtype.val (unit_inj' a s e'))).elim
    rfl
  simp

theorem change (i : ↥S) :
    price a s (Branched.increase x r live b) i = price a s x i + 2*(b i.val.val:ℤ) := by
  rw [price,v.added,v.extra active]
  rfl

theorem adjust :
    Mounted a s (Branched.increase x r live b) R (refresh a R P (Branched.increase x r live b)) := by
  let q := (Branched.increase x r live b).1.1.2
  let f := dummyRow a
  have t (i : Fin n) (d : f (Wedge.home R i)) : (piles n (Branched.start x 0) i).1 = 0 :=
    v.flat _ (protected_of_home v.aux.single i d)
  have same (i : Fin n) : tint (q i.val) = tint (x.1.1.2 i.val) := tint_even _ (v.added _ _ i)
  have other (i : Fin n) (e : ¬f (Wedge.home R i)) :
      evalAt n x.1.1.2 i = evalAt n q i := by
    change x.1.1.2 i.val = (Branched.increase x r live b).1.1.2 i.val
    rw [v.added,v.none active i]
    · simp
    rintro j rfl
    apply e
    have m := marked a s j
    rw [← mates,Wedge.home,(v.aux.single _ m).mate.1,v.aux.head _ m]
    exact m
  have free (j : Fin n) (e : f j) : q j.val = 0 := by
    change (Branched.increase x r live b).1.1.2 _ = 0
    rw [v.added,v.none active j,v.quiet _ e]
    · simp
    rintro i rfl
    exact v.free _ e
  have l := v.stack.saved
  refine ⟨⟨⟨v.stack.root.data,?_,?_,?_⟩,v.stack.clean,replace_load l other t⟩,
      replace_aux l other t paint_odd v.aux.gates v.aux.head v.aux.single,v.bij,v.pins,
      free,v.flat,v.dead⟩
  · intro i j e
    change 0 ≤ (Branched.increase x r live b).1.1.2 i.val + (Branched.increase x r live b).1.1.2 j.val
    rw [v.added,v.added]
    have b : 0 ≤ x.1.1.2 i.val + x.1.1.2 j.val := v.stack.root.pair i j e
    omega
  · intro i e
    change (0:ℤ) ≤ 0 + q i.val
    rw [free i (by by_contra y;exact e (v.aux.gates.offGate _ y)),zero_add]
  intro i
  exact (same _).trans ((v.stack.root.same i).trans (same _).symm)

theorem repriced :
    ask a s (Branched.increase x r live b) R (refresh a R P (Branched.increase x r live b)) = shifted (ask a s x R P) (uplift S b) := by
  funext i j u
  apply propext
  rw [ask,refresh_pays,v.change active,v.change active,shifted,ask,uplift,uplift]
  exact iff_of_eq (congrArg (pays a R P _) (by ring))

end Mounted
end NR15.Flag.Stroke
