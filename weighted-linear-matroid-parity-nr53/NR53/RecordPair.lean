import NR53.BranchSave
import NR53.Settlement
import NR53.Repricing

/-! The original price of one physical axis can change only
when that axis belongs to an unchanged ordinary pair at depth
zero. The two changes in such a pair will cancel. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Skew.Hubs Front Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {o : H → Prop} {t : ℕ}
namespace Recording
variable (g : Guide E) 
  (x₀ : Data F)

def newFrame (i : Fin n) :=
  g.stage.level i = 2 ∧ ¬Save.Fused g (g.toHead i)

theorem push_at (z : newFrame g i) :
    Save.record g x₀ h t i = Pile.add (h i) t (Wedge.home R i).val (g.coeff i) x₀ i.val := by
  rw [Save.record,ite_eq_right z.2,Save.update,ite_eq_left z.1]

theorem steady_at (z : ¬newFrame g i) : Wedge.home R i = g.stage.pin i := by
  refine (old g (g.toHead i) ?_ i rfl).1
  change ¬(g.stage.level (g.stage.pin i) = 2 ∧ _)
  rw [g.stage.common]
  exact z

def shift (i : Fin n) (h : Fin n → Pile F) (t : ℕ) :=
  if (h i).1 = 0 ∧ ¬newFrame g i then (t:ℤ) * g.velocity i else 0

theorem original (h : Fin n → Pile F) (t : ℕ) (p : Fin n → ℤ) (i : Fin n)
    (v : g.stage.level i = 1 → 0 < (h i).1 → t ≤ (h i).1) :
    startPrices (Save.record g x₀ h t) g.stage.pin (g.advance p t) i =
      startPrices h (Wedge.home R) p i + shift g i h t := by
  unfold startPrices shift
  by_cases f : newFrame g i
  · rw [push_at g x₀ f,ite_eq_right (fun q => q.2 f),add_zero]
    have e : g.advance p t i = p i - adjust i.val (g.stage.pin i).val t := by
      rw [Guide.advance,g.speed,adjust]
      by_cases m : g.stage.pin i = i
      · simp [f.1,m]
      have b : i.val ≠ (g.stage.pin i).val := fun u => m (Fin.ext u.symm)
      simp [f.1,m,b]; ring
    rw [e,original_add]
  rw [steady_at g f,Guide.advance,g.speed]
  have b := g.stage.max i
  have e : g.stage.pin i = i ↔ i.val = (g.stage.pin i).val :=
    ⟨fun a => congrArg Fin.val a.symm,fun a => (Fin.ext a).symm⟩
  have h₂ : Save.Fused g (g.toHead i) ↔ g.stage.level i = 2 :=
    ⟨fun e => (g.stage.common i).symm ▸ e.1,fun a => Classical.byContradiction fun u => f ⟨a,u⟩⟩
  rw [Save.record]
  have split : g.stage.level i = 0 ∨ g.stage.level i = 1 ∨ g.stage.level i = 2 := by omega
  rcases split with y|y|y
  · simp [h₂,y,Save.update]
  · by_cases l : (h i).1 = 0
    · simp [h₂,y,Save.update,originalPrice,Pile.resize,buried,adjust,e,f,l]
      ring
    by_cases d : i.val = (g.stage.pin i).val <;>
      simp [h₂,y,Save.update,originalPrice,Pile.resize,buried,adjust,e,f,l,d,
        Nat.cast_sub (v y (Nat.pos_of_ne_zero l))]
    ring
  by_cases l : (h i).1 = 0 <;> by_cases d : i.val = (g.stage.pin i).val <;>
    simp [h₂,y,originalPrice,Pile.resize,buried,adjust,e,f,l,d,longer] <;> ring

/-! Two sibling leaves have opposite residual price changes. -/
section
open Reprice
variable {K : Type} {τ : Task K n}

def label (τ : Task K n) (i : Fin n) := τ.snd (τ.name i)

omit [Fintype U] in
theorem label_pair (τ : Task K n) (k : K) : label τ (τ.fst k) = label τ (τ.snd k) := by
  simp [label]

omit [Fintype U] in
theorem leaf_head (q : View A (label τ) h a B u) (i : Fin n) (e : (h i).2.1 = 0) :
    τ.name (a i) = τ.name i := by
  cases q.here i with
  | leaf y b _ _ _ =>
    have m := congrArg τ.name ((b i).mp rfl)
    simpa [label] using m.symm
  | node _ _ _ p _ _ _ =>
    have m := p.exists_at i rfl
    omega

theorem opposite (e : g.stage.pin i = g.stage.pin k)
    (b : g.stage.level i = g.stage.level k)
    (m : g.stage.pin i = i ∨ g.stage.pin i = k) (v : i ≠ k) :
    g.velocity i + g.velocity k = 0 := by
  rw [g.speed i,g.speed k,← b,← e]
  rcases m with y|y
  · simp [y,v]; split_ifs <;> omega
  simp [y,Ne.symm v]; split_ifs <;> omega

theorem pair_sum (q : View A (label τ) h (Wedge.home R) B u)
    (l : Loaded R s p h P) (y : ∀ i, TrueDepth (h i)) (k : K) :
    shift g (τ.fst k) h t + shift g (τ.snd k) h t = 0 := by
  have e := q.covers _ _ (label_pair τ k)
  have f := (home_iff R _ _).mp e
  have d := g.together f
  have z : g.toHead (τ.fst k) = g.toHead (τ.snd k) := Subtype.ext d
  have b : g.stage.level (τ.fst k) = g.stage.level (τ.snd k) := by
    rw [← g.stage.common (τ.fst k),d,g.stage.common]
  have m : newFrame g (τ.fst k) ↔ newFrame g (τ.snd k) := by unfold newFrame; rw [b,z]
  have j : (h (τ.fst k)).1 = (h (τ.snd k)).1 :=
    ((l _).size _ f).trans ((l _).size _ rfl).symm
  simp only [shift,← j,← m]
  split
  next r =>
    have a := leaf_head q (τ.fst k) ((y _).head.mp r.1)
    rw [τ.left,steady_at g r.2] at a
    rw [← mul_add,opposite g d b (τ.pairs _ a) (τ.diff k),mul_zero]
  exact zero_add _

end

end Recording

end NR53.Phys
