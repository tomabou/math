import WeightedEdmonds.Model.Syntax

/-!
# Cost calculus uniform in the physical field

The classifier of the input family is proof-only. An execution receives
only the same data as before. A single program and a single pair of degree
bounds must work simultaneously in every fiber.
-/

noncomputable section
set_option autoImplicit false
namespace UCost
open Cost (Val Prog Op Result nb ib)

structure Spec where
  I : Type
  K : I → Type
  physical : ∀ i, Field (K i)
  H : ∀ i, K i → ℕ
  k : I → Type
  working : ∀ i, Field (k i)
  /-- Binary schedules may count the weight lengths in the time
  parameter. The outer strongly polynomial schedule cannot. -/
  binary : Prop := True

attribute [instance] Spec.physical Spec.working

structure Env (S : Spec) {X : Type} (χ : X → S.I) where
  size : X → ℕ
  bits : X → ℕ
  le : ∀ x, size x ≤ bits x
  data : (x : X) → Val (S.K (χ x))
  fiber : ∀ x, S.binary → (∀ a, S.H (χ x) a = 0) → bits x = size x
  fit : ∃ c : ℕ, ∀ x, (data x).height (S.H (χ x)) ≤ (bits x + 2)^c

variable {S : Spec} {X Y : Type} {χ : X → S.I}

theorem Env.plain (E : Env S χ) (b : S.binary) (h : ∀ i a, S.H i a = 0) : E.bits = E.size :=
  funext fun x => E.fiber x b (h _)

def Small (E : Env S χ) (f : X → ℕ) : Prop := ∃ c : ℕ, ∀ x, f x ≤ (E.size x + 2)^c
def Bits (E : Env S χ) (f : X → ℕ) : Prop := ∃ c : ℕ, ∀ x, f x ≤ (E.bits x + 2)^c

def P (E : Env S χ) (f : (x : X) → Val (S.K (χ x))) : Prop :=
  ∃ p : Prog, (∀ x, (p.run (S.H (χ x)) (E.data x)).out = f x) ∧
    Small E (fun x => (p.run (S.H (χ x)) (E.data x)).time) ∧
    Bits E (fun x => (p.run (S.H (χ x)) (E.data x)).peak)

def N (E : Env S χ) (n : X → ℕ) : Prop := P E (fun x => .nat (n x)) ∧ Small E n
def I (E : Env S χ) (z : X → ℤ) : Prop := P E (fun x => .int (z x))
def B (E : Env S χ) (p : X → Prop) : Prop := P E (fun x => .flag (p x))

structure From (E : Env S χ) (σ : Y → X) (D : Env S (χ ∘ σ)) : Prop where
  read : P D (fun y => E.data (σ y))
  size : Small D (fun y => E.size (σ y))
  bits : Bits D (fun y => E.bits (σ y))

end UCost

end

/-! Closure rules for the two independent polynomial bounds. -/
noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)
variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S ((χ ∘ σ) ∘ τ)}
  {f g : X → ℕ}

export Cost (nb_le nb_mono)

private theorem add_aux {n a b i j : ℕ} (ha : a ≤ (n+2)^i)
    (hb : b ≤ (n+2)^j) : a+b ≤ (n+2)^(max i j + 1) := by
  have h₁ := ha.trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_left i j))
  have h₂ := hb.trans (Nat.pow_le_pow_right (by omega : 0 < n+2) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add h₁ h₂).trans ((Nat.mul_two _).symm.le.trans
    (Nat.mul_le_mul_left _ (by omega : 2 ≤ n+2)))

private theorem const_aux (n a : ℕ) : a ≤ (n+2)^a :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) a)

namespace Small

theorem mono (hf : Small E f) (h : ∀ x, g x ≤ f x) : Small E g := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun x => (h x).trans (ha x)⟩

theorem const (n : ℕ) : Small E (fun _ => n) := ⟨n,fun _ => const_aux _ n⟩

theorem self (E : Env S χ) : Small E E.size := ⟨1,fun x => by simp⟩

theorem add (hf : Small E f) (hg : Small E g) : Small E (fun x => f x + g x) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨max i j + 1,fun x => add_aux (hi x) (hj x)⟩

theorem mul (hf : Small E f) (hg : Small E g) : Small E (fun x => f x * g x) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun x => (Nat.mul_le_mul (hi x) (hj x)).trans (pow_add _ i j).symm.le⟩

theorem max (hf : Small E f) (hg : Small E g) : Small E (fun x => Max.max (f x) (g x)) :=
  (hf.add hg).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem pow (hf : Small E f) (a : ℕ) : Small E (fun x => f x ^ a) := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i*a,fun x => (Nat.pow_le_pow_left (hi x) a).trans (pow_mul _ i a).symm.le⟩

theorem reindex (hf : Small E f)
    (h : Small D (fun y => E.size (σ y))) : Small D (fun y => f (σ y)) := by
  obtain ⟨i,hi⟩ := hf
  exact ((h.add (const 2)).pow i).mono (fun y => hi (σ y))

theorem nb (hf : Small E f) : Small E (fun x => Cost.nb (f x)) :=
  (hf.add (.const 1)).mono (fun _ => nb_le _)

theorem sum {n : X → ℕ} (hn : Small E n) {a : (x : X) → Fin (n x) → ℕ}
    {b : X → ℕ} (hb : Small E b) (h : ∀ x i, a x i ≤ b x) :
    Small E (fun x => ∑ i, a x i) := by
  apply (hn.mul hb).mono
  intro x
  simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h x i))

end Small

namespace Bits

theorem mono (hf : Bits E f) (h : ∀ x, g x ≤ f x) : Bits E g := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨a,fun x => (h x).trans (ha x)⟩

theorem congr (hf : Bits E f) (h : ∀ x, f x = g x) : Bits E g :=
  (funext h) ▸ hf

theorem const (n : ℕ) : Bits E (fun _ => n) := ⟨n,fun _ => const_aux _ n⟩

theorem self (E : Env S χ) : Bits E E.bits := ⟨1,fun x => by simp⟩

theorem add (hf : Bits E f) (hg : Bits E g) : Bits E (fun x => f x + g x) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨max i j + 1,fun x => add_aux (hi x) (hj x)⟩

theorem mul (hf : Bits E f) (hg : Bits E g) : Bits E (fun x => f x * g x) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨i+j,fun x => (Nat.mul_le_mul (hi x) (hj x)).trans (pow_add _ i j).symm.le⟩

theorem max (hf : Bits E f) (hg : Bits E g) : Bits E (fun x => Max.max (f x) (g x)) :=
  (hf.add hg).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem pow (hf : Bits E f) (a : ℕ) : Bits E (fun x => f x ^ a) := by
  obtain ⟨i,hi⟩ := hf
  exact ⟨i*a,fun x => (Nat.pow_le_pow_left (hi x) a).trans (pow_mul _ i a).symm.le⟩

theorem reindex (hf : Bits E f)
    (h : Bits D (fun y => E.bits (σ y))) : Bits D (fun y => f (σ y)) := by
  obtain ⟨i,hi⟩ := hf
  exact ((h.add (const 2)).pow i).mono (fun y => hi (σ y))

theorem nb (hf : Bits E f) : Bits E (fun x => Cost.nb (f x)) :=
  (hf.add (.const 1)).mono (fun _ => nb_le _)

theorem sup {ι : X → Type} [∀ x, Fintype (ι x)] {a : (x : X) → ι x → ℕ}
    {b : X → ℕ} (hb : Bits E b) (h : ∀ x i, a x i ≤ b x) :
    Bits E (fun x => Finset.univ.sup (a x)) :=
  hb.mono fun x => Finset.sup_le (fun i _ => h x i)

end Bits

theorem Small.bits (h : Small E f) : Bits E f := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,fun x => (hi x).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (E.le x) 2) _)⟩

theorem Env.input (E : Env S χ) : Bits E (fun x => (E.data x).height (S.H (χ x))) := E.fit

theorem Small.comp (hf : Small E f) (e : From E σ D) : Small D (fun y => f (σ y)) :=
  hf.reindex e.size

theorem Bits.comp (hf : Bits E f) (e : From E σ D) : Bits D (fun y => f (σ y)) :=
  hf.reindex e.bits

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {f g : (x : X) → Val (S.K (χ x))}

theorem P.bits (h : P E f) : Bits E (fun x => (f x).height (S.H (χ x))) := by
  obtain ⟨p,hp,_,hb⟩ := h
  exact hb.mono (fun x => by rw [← hp]; exact Prog.output_le _ _)

theorem P.congr (h : P E f) (e : ∀ x, f x = g x) : P E g := (funext e) ▸ h

theorem P.input (E : Env S χ) : P E E.data :=
  ⟨.atom .copy,fun _ => rfl,.const 1,E.input⟩

theorem P.op (hf : P E f) (o : Op) (eq : ∀ x, o.apply (f x) = g x)
    (hb : Bits E (fun x => (g x).height (S.H (χ x)))) : P E g := by
  obtain ⟨p,hp,ht,hw⟩ := hf
  refine ⟨.seq p (.atom o),fun x => ?_,ht.add (.const o.steps),?_⟩
  · simp only [Prog.run,Prog.series,hp,eq]
  · simp only [Prog.run,Prog.series,hp,eq]
    exact hw.max hb

theorem P.pair (hf : P E f) (hg : P E g) : P E (fun x => .pair (f x) (g x)) := by
  obtain ⟨p,hp,ht,hw⟩ := hf
  obtain ⟨q,hq,hs,hv⟩ := hg
  exact ⟨.pair p q,fun x => by simp only [Prog.run,Prog.both,hp,hq],
    (ht.add hs).add (.const 2),hw.max hv⟩

theorem P.fst (hf : P E f) : P E (fun x => (f x).fst) := by
  apply hf.op .fst (fun _ => rfl)
  apply (hf.bits.add (.const 1)).mono
  intro x
  cases f x <;> simp [Op.apply,Val.fst,Val.height,nb]
  all_goals omega

theorem P.snd (hf : P E f) : P E (fun x => (f x).snd) := by
  apply hf.op .snd (fun _ => rfl)
  apply (hf.bits.add (.const 1)).mono
  intro x
  cases f x <;> simp [Op.apply,Val.snd,Val.height,nb]
  all_goals omega

theorem P.comp (hf : P E f) (e : From E σ D) : P D (fun y => f (σ y)) := by
  obtain ⟨p,hp,ht,hw⟩ := hf
  obtain ⟨q,hq,hs,hv⟩ := e.read
  refine ⟨.seq q p,fun y => ?_,?_,?_⟩
  · simp only [Prog.run,Prog.series,hq]
    exact hp _
  · simp only [Prog.run,Prog.series,hq]
    exact hs.add (ht.comp e)
  · simp only [Prog.run,Prog.series,hq]
    exact hv.max (hw.comp e)

theorem From.refl (E : Env S χ) : From E (fun x => x) E := ⟨P.input E,.self E,.self E⟩
theorem From.trans (e : From E σ D) (a : From D τ U) :
    From E (fun z => σ (τ z)) U := ⟨e.read.comp a,e.size.comp a,e.bits.comp a⟩

/-- Restriction of an input family. No new runtime information. -/
def Env.pull (E : Env S χ) (σ : Y → X) : Env S (χ ∘ σ) where
  data y := E.data (σ y)
  size y := E.size (σ y)
  bits y := E.bits (σ y)
  le _ := E.le _
  fiber y h := E.fiber (σ y) h
  fit := let ⟨c,h⟩ := E.fit; ⟨c,fun _ => h _⟩

theorem Env.to_pull (E : Env S χ) (σ : Y → X) : From E σ (E.pull σ) :=
  ⟨P.input _,Small.self _,Bits.self _⟩

/-- Scope with one extra variable, used for loops and array indices. -/
def Env.bind (E : Env S χ) (f : (x : X) → Val (S.K (χ x))) (h : Bits E (fun x => (f x).height (S.H (χ x)))) :
    Env S χ where
  size := E.size
  bits := E.bits
  le := E.le
  fiber := E.fiber
  data x := .pair (E.data x) (f x)
  fit := by simp only [Val.height]; exact E.input.max h

theorem Env.to_bind (E : Env S χ) (f : (x : X) → Val (S.K (χ x)))
    (h : Bits E (fun x => (f x).height (S.H (χ x)))) :
    From E (fun x => x) (E.bind f h) :=
  ⟨(P.input (E.bind f h)).fst,Small.self E,Bits.self E⟩

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {f g : (x : X) → Val (S.K (χ x))} {p q : X → Prop}
open scoped Classical

theorem P.split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → P D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → P D (fun y => f (σ y))) :
    P E f := by
  obtain ⟨t,ht,⟨ct,hct⟩,⟨bt,hbt⟩⟩ := h
  obtain ⟨a,ha,⟨ca,hca⟩,⟨ba,hba⟩⟩ := l (E.to_pull (@Subtype.val _ p)) (fun y => y.2)
  obtain ⟨b,hb,⟨cb,hcb⟩,⟨bb,hbb⟩⟩ :=
    r (E.to_pull (@Subtype.val _ (fun x => ¬p x))) (fun y => y.2)
  let n := max ca cb
  let m := max ba bb
  have aj : ∀ x, (Prog.run (S.H (χ x)) (.cond t a b) (E.data x)).out = f x ∧
      (Prog.run (S.H (χ x)) (.cond t a b) (E.data x)).time ≤ (E.size x + 2)^ct + (E.size x + 2)^n + 1 ∧
      (Prog.run (S.H (χ x)) (.cond t a b) (E.data x)).peak ≤
        max ((E.bits x + 2)^bt) ((E.bits x + 2)^m) := by
    intro x
    by_cases h : p x
    · let y : Subtype p := ⟨x,h⟩
      simp only [Prog.run,Prog.branch,ht,Val.flag,if_pos h,Val.asN,one_ne_zero,if_false]
      exact ⟨ha y,Nat.add_le_add_right (Nat.add_le_add (hct x)
        ((hca y).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)))) _,
        max_le_max (hbt x) ((hba y).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..)))⟩
    · let y : {x // ¬ p x} := ⟨x,h⟩
      simp only [Prog.run,Prog.branch,ht,Val.flag,if_neg h,Val.asN,if_true]
      exact ⟨hb y,Nat.add_le_add_right (Nat.add_le_add (hct x)
        ((hcb y).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)))) _,
        max_le_max (hbt x) ((hbb y).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..)))⟩
  have s := (Small.self E).add (.const 2)
  have w := (Bits.self E).add (.const 2)
  exact ⟨.cond t a b,fun x => (aj x).1,
    (((s.pow ct).add (s.pow n)).add (.const 1)).mono (fun x => (aj x).2.1),
    ((w.pow bt).max (w.pow m)).mono (fun x => (aj x).2.2)⟩

theorem P.ite [DecidablePred p] (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → P D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → P D (fun y => g (σ y))) :
    P E (fun x => if p x then f x else g x) := by
  apply P.split h
  · intro _ _ _ e a
    exact (l e a).congr fun y => (if_pos (a y)).symm
  · intro _ _ _ e a
    exact (r e a).congr fun y => (if_neg (a y)).symm

theorem P.branch [DecidablePred p] (h : B E p) (l : P E f) (r : P E g) :
    P E (fun x => if p x then f x else g x) :=
  P.ite h (fun e _ => l.comp e) (fun e _ => r.comp e)

theorem P.lit (n : ℕ) : P E (fun _ => .nat n) := by
  induction n with
  | zero => exact ⟨.atom .zeroN,fun _ => rfl,.const 1,.const (nb 0)⟩
  | succ n ih =>
    have one : P E (fun _ => .nat 1) := ⟨.atom .oneN,fun _ => rfl,.const 1,.const (nb 1)⟩
    exact (ih.pair one).op .add (fun _ => rfl) (.const (nb (n+1)))

theorem P.test (hf : P E f) (o : Op) (eq : ∀ x, o.apply (f x) = .flag (p x)) :
    B E p := by
  refine hf.op o eq ?_
  apply (Bits.const 2).mono
  intro x
  simp only [Val.flag,Val.height]
  split <;> decide

namespace B

theorem comp (h : B E p) (e : From E σ D) : B D (fun y => p (σ y)) := P.comp (f := fun x => Val.flag (p x)) h e
theorem congr (h : B E p) (e : ∀ x, p x ↔ q x) : B E q :=
  (funext (fun x => propext (e x))) ▸ h

theorem const (a : Prop) : B E (fun _ => a) := P.lit (if a then 1 else 0)
theorem split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → B D (fun y => q (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → B D (fun y => q (σ y))) :
    B E q := P.split h l r

theorem not (h : B E p) : B E (fun x => ¬ p x) := by
  apply split h
  · intro _ _ _ _ a; exact (const False).congr fun y => by simp [a y]
  · intro _ _ _ _ a; exact (const True).congr fun y => by simp [a y]

theorem and (h : B E p) (b : B E q) : B E (fun x => p x ∧ q x) := by
  apply split h
  · intro _ _ _ e a; exact (b.comp e).congr fun y => by simp [a y]
  · intro _ _ _ _ a; exact (const False).congr fun y => by simp [a y]

theorem or (h : B E p) (b : B E q) : B E (fun x => p x ∨ q x) := by
  apply split h
  · intro _ _ _ _ a; exact (const True).congr fun y => by simp [a y]
  · intro _ _ _ e a; exact (b.comp e).congr fun y => by simp [a y]

theorem imp (h : B E p) (b : B E q) : B E (fun x => p x → q x) :=
  (h.not.or b).congr (fun _ => by tauto)

theorem iff (h : B E p) (b : B E q) : B E (fun x => p x ↔ q x) :=
  ((h.imp b).and (b.imp h)).congr (fun _ => iff_iff_implies_and_implies.symm)

end B

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

theorem Small.split {p : X → Prop} {f : X → ℕ}
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → Small D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → Small D (fun y => f (σ y))) :
    Small E f := by
  obtain ⟨a,ha⟩ := l (E.to_pull (@Subtype.val _ p)) (fun y => y.2)
  obtain ⟨b,hb⟩ := r (E.to_pull (@Subtype.val _ (fun x => ¬p x))) (fun y => y.2)
  refine ⟨Max.max a b,fun x => ?_⟩
  by_cases h : p x
  · exact (ha ⟨x,h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))
  · exact (hb ⟨x,h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))
theorem Bits.split {p : X → Prop} {f : X → ℕ}
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → Bits D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → Bits D (fun y => f (σ y))) :
    Bits E f := by
  obtain ⟨a,ha⟩ := l (E.to_pull (@Subtype.val _ p)) (fun y => y.2)
  obtain ⟨b,hb⟩ := r (E.to_pull (@Subtype.val _ (fun x => ¬p x))) (fun y => y.2)
  refine ⟨Max.max a b,fun x => ?_⟩
  by_cases h : p x
  · exact (ha ⟨x,h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left ..))
  · exact (hb ⟨x,h⟩).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right ..))

namespace N
variable {f g : X → ℕ} {p : X → Prop}
theorem code (h : N E f) : P E (fun x => .nat (f x)) := h.1
theorem small (h : N E f) : Small E f := h.2

theorem comp (h : N E f) (e : From E σ D) : N D (fun y => f (σ y)) :=
  ⟨P.comp (f := fun x => .nat (f x)) h.1 e,h.2.comp e⟩

theorem congr (h : N E f) (e : ∀ x, f x = g x) : N E g := (funext e) ▸ h

theorem split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → N D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → N D (fun y => f (σ y))) :
    N E f := ⟨P.split h (fun e a => (l e a).1) (fun e a => (r e a).1),
  Small.split (p := p) (fun e a => (l e a).2) (fun e a => (r e a).2)⟩

theorem ite [DecidablePred p] (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → N D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → N D (fun y => g (σ y))) :
    N E (fun x => if p x then f x else g x) := by
  apply N.split h
  · intro _ _ _ e a
    exact (l e a).congr fun y => (if_pos (a y)).symm
  · intro _ _ _ e a
    exact (r e a).congr fun y => (if_neg (a y)).symm

theorem branch [DecidablePred p] (h : B E p) (l : N E f) (r : N E g) :
    N E (fun x => if p x then f x else g x) :=
  N.ite h (fun e _ => l.comp e) (fun e _ => r.comp e)

theorem const (n : ℕ) : N E (fun _ => n) := ⟨.lit n, .const n⟩

theorem calcOp {b : (x : X) → Val (S.K (χ x))} (hb : P E b) (o : Op)
    (h : ∀ x, o.apply (b x) = .nat (f x)) (s : Small E f) : N E f :=
  ⟨hb.op o h (by simp only [Val.height]; exact s.nb.bits),s⟩

theorem add (hf : N E f) (hg : N E g) : N E (fun x => f x + g x) :=
  calcOp (hf.code.pair hg.code) .add (fun _ => rfl) (hf.small.add hg.small)

theorem mul (hf : N E f) (hg : N E g) : N E (fun x => f x * g x) :=
  calcOp (hf.code.pair hg.code) .mul (fun _ => rfl) (hf.small.mul hg.small)

theorem sub (hf : N E f) (hg : N E g) : N E (fun x => f x - g x) :=
  calcOp (hf.code.pair hg.code) .sub (fun _ => rfl) (hf.small.mono (fun _ => Nat.sub_le ..))

theorem le (hf : N E f) (hg : N E g) : B E (fun x => f x ≤ g x) :=
  (hf.code.pair hg.code).test .le (fun _ => rfl)

theorem eq (hf : N E f) (hg : N E g) : B E (fun x => f x = g x) :=
  (hf.code.pair hg.code).test .eq (fun _ => rfl)

theorem ne (hf : N E f) (hg : N E g) : B E (fun x => f x ≠ g x) := (hf.eq hg).not

theorem lt (hf : N E f) (hg : N E g) : B E (fun x => f x < g x) :=
  (hg.le hf).not.congr fun _ => not_le

theorem max (hf : N E f) (hg : N E g) : N E (fun x => Max.max (f x) (g x)) :=
  (branch (hf.le hg) hg hf).congr (fun _ => by split <;> omega)

theorem min (hf : N E f) (hg : N E g) : N E (fun x => Min.min (f x) (g x)) :=
  (branch (hf.le hg) hf hg).congr (fun _ => by split <;> omega)

theorem pow (hf : N E f) (a : ℕ) : N E (fun x => f x ^ a) := by
  induction a with
  | zero => simpa using (const (E := E) 1)
  | succ n ih => exact (ih.mul hf).congr (fun _ => (pow_succ ..).symm)

end N

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

export Cost (lt_two_nb nb_of_lt nb_of_le nb_mul nb_add ib_neg ib_add ib_mul)

namespace I
variable {f g : X → ℤ} {p : X → Prop}

theorem code (h : I E f) : P E (fun x => .int (f x)) := h
theorem bits (h : I E f) : Bits E (fun x => ib (f x)) := by
  have := h.code.bits
  simp only [Val.height] at this
  exact this

theorem comp (h : I E f) (e : From E σ D) : I D (fun y => f (σ y)) :=
  P.comp (f := fun x => Val.int (f x)) h e

theorem congr (h : I E f) (e : ∀ x, f x = g x) : I E g := (funext e) ▸ h

theorem split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → I D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → I D (fun y => f (σ y))) :
    I E f := P.split h l r

theorem ite [DecidablePred p] (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → I D (fun y => f (σ y)))
    (r : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → I D (fun y => g (σ y))) :
    I E (fun x => if p x then f x else g x) := by
  apply I.split h
  · intro _ _ _ e a
    exact (l e a).congr fun y => (if_pos (a y)).symm
  · intro _ _ _ e a
    exact (r e a).congr fun y => (if_neg (a y)).symm

theorem branch [DecidablePred p] (h : B E p) (l : I E f) (r : I E g) :
    I E (fun x => if p x then f x else g x) :=
  I.ite h (fun e _ => l.comp e) (fun e _ => r.comp e)

theorem calcOp {b : (x : X) → Val (S.K (χ x))} (hb : P E b) (o : Op)
    (h : ∀ x, o.apply (b x) = .int (f x)) (s : Bits E (fun x => ib (f x))) : I E f :=
  hb.op o h (by simp only [Val.height]; exact s)

theorem ofNat {n : X → ℕ} (hn : N E n) : I E (fun x => ↑(n x)) :=
  calcOp hn.code .castZ (fun _ => rfl) (hn.small.nb.bits.add (.const 1))

theorem toNat (h : I E f) (hs : Small E (fun x => (f x).toNat)) :
    N E (fun x => (f x).toNat) := N.calcOp h.code .toNat (fun _ => rfl) hs

theorem neg (h : I E f) : I E (fun x => -f x) :=
  calcOp h.code .negZ (fun _ => rfl) (h.bits.congr fun _ => (ib_neg _).symm)

theorem const (z : ℤ) : I E (fun _ => z) := by
  by_cases e : 0 ≤ z
  · exact (ofNat (.const z.toNat)).congr fun _ => by omega
  · exact (ofNat (.const (-z).toNat)).neg.congr fun _ => by omega

theorem add (h : I E f) (j : I E g) : I E (fun x => f x + g x) :=
  calcOp (h.code.pair j.code) .addZ (fun _ => rfl)
    ((h.bits.add j.bits).mono (fun _ => ib_add ..))

theorem sub (h : I E f) (j : I E g) : I E (fun x => f x - g x) :=
  (h.add j.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem mul (h : I E f) (j : I E g) : I E (fun x => f x * g x) :=
  calcOp (h.code.pair j.code) .mulZ (fun _ => rfl)
    ((h.bits.add j.bits).mono (fun _ => ib_mul ..))

theorem le (hf : I E f) (hg : I E g) : B E (fun x => f x ≤ g x) :=
  (hf.code.pair hg.code).test .leZ (fun _ => rfl)

theorem eq (hf : I E f) (hg : I E g) : B E (fun x => f x = g x) :=
  (hf.code.pair hg.code).test .eqZ (fun _ => rfl)

theorem ne (hf : I E f) (hg : I E g) : B E (fun x => f x ≠ g x) := (hf.eq hg).not
theorem lt (hf : I E f) (hg : I E g) : B E (fun x => f x < g x) :=
  (hg.le hf).not.congr fun _ => not_le

theorem max (hf : I E f) (hg : I E g) : I E (fun x => Max.max (f x) (g x)) :=
  (branch (hf.le hg) hg hf).congr (fun _ => by split <;> omega)
theorem abs (h : I E f) : I E (fun x => |f x|) :=
  (h.max h.neg).congr (fun _ => abs_eq_max_neg.symm)

end I

theorem N.cast {f : X → ℕ} (h : N E f) : I E (fun x => ↑(f x)) := I.ofNat h

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {n : X → ℕ} {a : (x : X) → Fin (n x) → Val (S.K (χ x))}

def Env.index (E : Env S χ) (hn : Small E n) :
    Env S (χ ∘ Sigma.fst (β := fun x => Fin (n x))) := by
  let W := E.pull (Sigma.fst (β := fun x => Fin (n x)))
  refine W.bind (fun y => .nat y.2.val) ?_
  simp only [Val.height]
  exact (hn.nb.bits.comp (E.to_pull _)).mono fun y => nb_mono (Fin.isLt _).le

theorem Env.to_index (E : Env S χ) (hn : Small E n) :
    From E Sigma.fst (E.index hn) := by
  unfold index
  exact (E.to_pull _).trans (Env.to_bind ..)

theorem Env.counter (E : Env S χ) (hn : Small E n) :
    N (E.index hn) (fun x => x.2.val) :=
  ⟨(P.input (E.index hn)).snd,
   (hn.comp (E.to_index hn)).mono (fun x => x.2.isLt.le)⟩

theorem P.vec (hn : N E n)
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      P D (fun y => a (σ y) (i y))) :
    P E (fun x => .vec (n x) (a x)) := by
  obtain ⟨p,hp,ht,hw⟩ := hn.code
  obtain ⟨q,hq,⟨i,hi⟩,⟨j,hj⟩⟩ :=
    ha (E.to_index hn.small) Sigma.snd (E.counter hn.small)
  let F (x : X) (y : Fin (n x)) := q.run (S.H (χ x)) (.pair (E.data x) (.nat y.val))
  have he (x : X) : (Prog.tab p q).run (S.H (χ x)) (E.data x) =
      (⟨.vec (n x) (a x),
        (p.run (S.H (χ x)) (E.data x)).time + 4 + ∑ y : Fin (n x), ((F x y).time + 6),
        max (p.run (S.H (χ x)) (E.data x)).peak
          (max (nb (n x)) (Finset.univ.sup fun y => (F x y).peak))⟩ : Result (S.K (χ x))) := by
    have hv : ∀ y, (F x y).out = a x y := fun y => hq ⟨x,y⟩
    rw [Prog.run]
    have h := hp x
    generalize p.run (S.H (χ x)) (E.data x) = r at h ⊢
    rcases r with ⟨u,v,w⟩
    change u = _ at h
    subst u
    simp only [Prog.table,Val.asN]
    change Result.mk (.vec (n x) (fun y => (F x y).out)) _ _ = _
    rw [funext hv]
  refine ⟨.tab p q, fun x => by rw [he],?_,?_⟩
  · simp only [he]
    exact (ht.add (.const 4)).add (hn.small.sum
      ((((Small.self E).add (.const 2)).pow i).add (.const 6))
        (fun x y => Nat.add_le_add_right (hi ⟨x,y⟩) _))
  · simp only [he]
    exact hw.max (hn.small.nb.bits.max
      ((((Bits.self E).add (.const 2)).pow j).sup (fun x y => hj ⟨x,y⟩)))

theorem P.get (ha : P E (fun x => .vec (n x) (a x)))
    {i : (x : X) → Fin (n x)} (hi : N E (fun x => (i x).val)) :
    P E (fun x => a x (i x)) := by
  refine (ha.pair hi.code).op .get (fun x => ?_) ?_
  · simp only [Op.apply,Val.fst,Val.snd,Val.asN,Val.get,dif_pos (i x).isLt]
  · apply ha.bits.mono
    intro x
    rw [Val.height]
    exact le_trans (Finset.le_sup (f := fun j => (a x j).height (S.H (χ x))) (Finset.mem_univ (i x)))
      (le_max_right ..)

theorem P.get_comp (ha : P E (fun x => .vec (n x) (a x))) (e : From E σ D)
    (i : (y : Y) → Fin (n (σ y))) (hi : N D (fun y => (i y).val)) :
    P D (fun y => a (σ y) (i y)) := (ha.comp e).get (i := i) hi

end UCost

end
