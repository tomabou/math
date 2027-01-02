import NR53.SafeDirs

/-! The response can use only parts of the source color. Here a
color is constant on a part. In the algorithm it is price parity.
Each admissible selection still uses an even number of coordinates
of each color, even with candidates sharing a pivot. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H}
variable {C : Type} {q : C} {μ : H → C} {x : I → F}

omit [Fintype U] in
theorem mono_on (m : R.On μ q x) : MonoRow (μ ∘ R.ofAxis) q x :=
  fun i e => by by_contra h; exact e (m i h)

def palette (R : Hubs D H) (μ : H → C) (q : C)
    (a : Graded D.B (μ ∘ R.ofAxis) id) (b : MonoRow (μ ∘ R.ofAxis) q D.c) :
    R.Envelope C :=
  R.envelope μ (fun g => g = q) (fun g x => R.On μ g x ∧ D.c ⬝ᵥ x = 0)
    (fun _ _ v => v.2)
    (fun _ _ _ n _ v _ w => by
      by_contra e
      exact n ((mono_on v.1).cross ((mono_on w.1).through a (fun _ => rfl)) e))
    (fun _ _ => Or.inl ⟨D.c,fun _ u h => ⟨u,h⟩⟩)
    (fun _ h _ u => ⟨u,by by_contra e; exact h (b.cross (mono_on u) e).symm⟩)

theorem color_only [Fintype C] (a : Graded D.B (μ ∘ R.ofAxis) id)
    (b : MonoRow (μ ∘ R.ofAxis) q D.c) (h : x ∈ R.W univ D.c) :
    R.On μ q x := by
  intro i e
  rw [← axis_dot x i]
  apply (R.palette μ q a b).test h
  intro g l y u
  rw [axis_dot]
  exact u.1 i (fun t => e (t.trans l))

theorem Guide.colored [Fintype C] (g : Guide E) (a : Graded D.B (μ ∘ R.ofAxis) id)
    (b : MonoRow (μ ∘ R.ofAxis) q D.c) (u : g.active i) :
    μ (R.ofAxis i) = q := by
  by_contra n
  exact one_ne_zero ((g.lead i).symm.trans (color_only a b (g.member u) i n))

end

/-! Current root contacts, prices, and their tight part. The color
of a part is the common parity of its axis prices. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ}

section

def tint (z : ℤ) : Fin 2 := ⟨(z % 2).toNat,by omega⟩

structure Scene (R : Hubs D H) (B : Matrix I I F) (c : I → F) (p : I → ℤ) (u : ℤ) : Prop where
  alt : Alt B
  pair : ∀ i j, B i j ≠ 0 → 0 ≤ p i + p j
  single : ∀ i, c i ≠ 0 → 0 ≤ u + p i
  edge : ∀ i j, D.B i j = if p i + p j = 0 then B i j else 0
  source : ∀ i, D.c i = if u + p i = 0 then c i else 0
  parity : ∀ i, tint (p (R.hub (R.ofAxis i))) = tint (p i)

namespace Scene
variable (a : Scene R B c p u)
include a

omit [Fintype U] in
theorem grade : Graded D.B p Neg.neg := by
  intro i j h
  rw [a.edge] at h
  split at h
  · omega
  · exact (h rfl).elim

omit [Fintype U] in
theorem mono : MonoRow p (-u) D.c := by
  intro i h
  rw [a.source] at h
  split at h
  · omega
  · exact (h rfl).elim

theorem falls (g : Guide E) (h : g.active i) : p i % 2 = u % 2 := by
  let m (k : H) := tint (p (R.hub k))
  have d : Graded D.B (m ∘ R.ofAxis) id := by
    intro i j e
    change tint (p (R.hub (R.ofAxis j))) = tint (p (R.hub (R.ofAxis i)))
    rw [a.parity,a.parity,a.grade i j e]
    apply Fin.ext
    change ((-p i)%2).toNat = (p i%2).toNat
    omega
  have b : MonoRow (m ∘ R.ofAxis) (tint u) D.c := by
    intro i e
    change tint (p (R.hub (R.ofAxis i))) = tint u
    rw [a.parity,a.mono i e]
    apply Fin.ext
    change ((-u)%2).toNat = (u%2).toNat
    omega
  have q := g.colored d b h
  change tint (p (R.hub (R.ofAxis i))) = tint u at q
  rw [a.parity] at q
  have t := congrArg Fin.val q
  change (p i%2).toNat = (u%2).toNat at t
  omega

theorem uniform (g : Guide E) (i : I) : MonoRow p (p i) (g.vec i) :=
  g.parallel a.grade neg_neg a.mono i

theorem scalar (g : Guide E) (i : I) :
    (c ⬝ᵥ g.vec i ≠ 0 → 0 ≤ u + p i) ∧
    D.c ⬝ᵥ g.vec i = if u + p i = 0 then c ⬝ᵥ g.vec i else 0 := by
  constructor
  · intro e
    by_contra n
    apply e
    apply sum_eq_zero
    intro j _
    by_cases q : c j = 0
    · rw [q,zero_mul]
    by_cases v : g.vec i j = 0
    · rw [v,mul_zero]
    exact False.elim (n (by rw [← a.uniform g i j v]; exact a.single j q))
  · split
    next e =>
      apply sum_congr rfl
      intro j _
      by_cases v : g.vec i j = 0
      · simp [v]
      rw [a.source,a.uniform g i j v,ite_eq_left e]
    next n =>
      apply sum_eq_zero
      intro j _
      by_cases v : g.vec i j = 0
      · simp [v]
      rw [a.source,a.uniform g i j v,ite_eq_right n,zero_mul]

end Scene

end

/-! Local movement at a root. Contacts are pulled back along the
simultaneous change of coordinates. Only entries at the same price
can contribute to a tight contact. -/
section

omit [DecidableEq I] in
theorem compare_form {A : Matrix I I F} {x y : I → F}
    (h : ∀ i j, x i ≠ 0 → y j ≠ 0 → A i j = B i j) :
    x ⬝ᵥ A *ᵥ y = x ⬝ᵥ B *ᵥ y := by
  apply sum_congr rfl
  intro i _
  by_cases u : x i = 0
  · simp [u]
  apply congrArg (x i * ·)
  apply sum_congr rfl
  intro j _
  by_cases v : y j = 0
  · simp [v]
  exact congrArg (· * y j) (h _ _ u v)

theorem safe_tick {v w r s : ℤ}
    (b : 0 ≤ v + w) (h : -1 ≤ r) (a : -1 ≤ s)
    (f : v + w = 0 → 0 ≤ r + s) (p : r = -1 → s = -1 → v % 2 = w % 2) :
    0 ≤ v + w + (r+s) := by
  omega

namespace Scene
variable (a : Scene R B c p u) (g : Guide E)
include a

theorem adapted (i j : I) :
    (g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0 → 0 ≤ p i + p j) ∧
    g.vec i ⬝ᵥ D.B *ᵥ g.vec j =
      if p i + p j = 0 then g.vec i ⬝ᵥ B *ᵥ g.vec j else 0 := by
  have z (A : Matrix I I F) (w : ∀ k l, g.vec i k ≠ 0 → g.vec j l ≠ 0 → A k l = 0) :
      g.vec i ⬝ᵥ A *ᵥ g.vec j = 0 := by
    rw [compare_form (B := 0) w,Matrix.zero_mulVec,dotProduct_zero]
  constructor
  · intro e
    by_contra n
    apply e
    apply z
    intro k l t m
    by_contra q
    exact n (by rw [← a.uniform g i k t,← a.uniform g j l m]; exact a.pair _ _ q)
  · split
    next e =>
      apply compare_form
      intro k l t m
      rw [a.edge,a.uniform g i k t,a.uniform g j l m,ite_eq_left e]
    next e =>
      apply z
      intro k l t m
      rw [a.edge,a.uniform g i k t,a.uniform g j l m,ite_eq_right e]

theorem unit_base (h : c ⬝ᵥ g.vec i ≠ 0) :
    0 ≤ u + p i + (-1+g.velocity i) := by
  have r := g.possible i
  obtain ⟨d,e⟩ := a.scalar g i
  apply safe_tick (d h) le_rfl (by omega)
  · intro n
    rw [ite_eq_left n] at e
    have m : ¬g.active i ∧ ¬E.dark (R.ofAxis i) :=
      not_or.mp fun v => h (e.symm.trans (g.silence v))
    rw [Guide.velocity,ite_eq_right m.1,ite_eq_right m.2]
    decide
  · exact fun _ s => (a.falls g ((g.falls _).mp s)).symm

theorem unit_edge (d : g.point i ≠ g.point j) (h : g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0) :
    0 ≤ p i + p j + (g.velocity i + g.velocity j) := by
  have r := g.possible i
  have s := g.possible j
  obtain ⟨m,e⟩ := a.adapted g i j
  apply safe_tick (m h) (by omega) (by omega)
  · intro n
    rw [ite_eq_left n] at e
    have v : g.vec i ⬝ᵥ D.B *ᵥ g.vec j ≠ 0 := e.symm ▸ h
    have b : g.velocity i = -1 → g.velocity j ≠ -1 :=
      fun a t => v (g.clear ((g.falls _).mp a) ((g.falls _).mp t) d)
    have o : g.velocity i = -1 → g.velocity j ≠ 0 :=
      fun a t => v (g.dark ((g.falls _).mp a) ((g.waits _).mp t))
    have y : g.velocity j = -1 → g.velocity i ≠ 0 := by
      intro t q
      exact v (by rw [D.form.skew,g.dark ((g.falls _).mp t) ((g.waits _).mp q),neg_zero])
    omega
  · exact fun x y => (a.falls g ((g.falls _).mp x)).trans
      (a.falls g ((g.falls _).mp y)).symm

end Scene

end

/-! A constant-speed interval, including a separate time limit
for each block that is being shortened. A maximal interior time is
certified by an actual equality, with no rounding event. -/
section

def Guide.Safe (g : Guide E) (B : Matrix I I F) (c : I → F)
    (p : I → ℤ) (u : ℤ) (limit : I → ℕ) (t : ℕ) :=
  (∀ i, t ≤ limit i) ∧
  (∀ i, c ⬝ᵥ g.vec i ≠ 0 → 0 ≤ u + p i + (t:ℤ)*(-1 + g.velocity i)) ∧
  (∀ i j, g.point i ≠ g.point j → g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0 →
    0 ≤ p i + p j + (t:ℤ)*(g.velocity i + g.velocity j))

def Guide.Event (g : Guide E) (B : Matrix I I F) (c : I → F)
    (p : I → ℤ) (u : ℤ) (limit : I → ℕ) (t : ℕ) :=
  (∃ i, t = limit i) ∨
  (∃ i, c ⬝ᵥ g.vec i ≠ 0 ∧ -1 + g.velocity i < 0 ∧
    u + p i + (t:ℤ)*(-1 + g.velocity i) = 0) ∨
  (∃ i j, g.point i ≠ g.point j ∧ g.vec i ⬝ᵥ B *ᵥ g.vec j ≠ 0 ∧
    g.velocity i + g.velocity j < 0 ∧ p i + p j + (t:ℤ)*(g.velocity i + g.velocity j) = 0)

theorem hits_zero {t : ℕ} {v w r s : ℤ} (h : -1 ≤ r) (a : -1 ≤ s)
    (p : r = -1 → s = -1 → v % 2 = w % 2)
    (x : 0 ≤ v + w + (t:ℤ)*(r+s))
    (y : ¬0 ≤ v + w + ((t+1:ℕ):ℤ)*(r+s)) :
    r+s < 0 ∧ v + w + (t:ℤ)*(r+s) = 0 := by
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at y
  have e : r+s < 0 := by omega
  by_cases b : r+s = -2
  · rw [b] at x y ⊢
    omega
  · omega

namespace Scene
variable (a : Scene R B c p u) (g : Guide E) {t : ℕ} {limit : I → ℕ}
include a

theorem start (v : ∀ i, 0 < limit i) : g.Safe B c p u limit 1 := by
  refine ⟨v,fun i h => ?_,fun i j d h => ?_⟩
  · simpa using a.unit_base g h
  · simpa using a.unit_edge g d h

theorem event (h : g.Safe B c p u limit t) (z : ¬ g.Safe B c p u limit (t+1)) :
    g.Event B c p u limit t := by
  rw [Guide.Safe] at z
  push Not at z
  by_contra n
  rw [Guide.Event] at n
  push Not at n
  obtain ⟨i,j,d,v,q⟩ := z (fun i => Nat.lt_of_le_of_ne (h.1 i) (n.1 i)) (by
    intro i w
    by_contra b
    have e := g.possible i
    obtain ⟨s,m⟩ := hits_zero le_rfl (by omega)
      (fun _ u => (a.falls g ((g.falls _).mp u)).symm) (h.2.1 i w) b
    exact n.2.1 i w s m)
  have r := g.possible i
  have s := g.possible j
  obtain ⟨y,m⟩ := hits_zero (by omega) (by omega)
    (fun x y => (a.falls g ((g.falls _).mp x)).trans
      (a.falls g ((g.falls _).mp y)).symm) (h.2.2 i j d v) (not_le.mpr q)
  exact n.2.2 i j d v y m

end Scene

end

end

end NR53.Skew.Hubs
