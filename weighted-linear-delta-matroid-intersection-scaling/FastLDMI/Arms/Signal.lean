import FastLDMI.Arms.Radical

/-! # A single column for all second probes

On a broken support a two-probe test succeeds exactly when both
functionals together separate the kernel. A response vector is selected
only for the semantic statements. No algorithm calls this choice.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {B : Matrix V V K}
  {s t : Finset V} {f r x y : V → K}

def separated (B : Matrix V V K) (s : Finset V) (f r : V → K) :=
  ∀ x, Null B s x → f ⬝ᵥ x = 0 → r ⬝ᵥ x = 0 → x = 0

omit [DecidableEq V] in
theorem tested (a : KernelTest B s f r) : separated B s f r := by
  intro x h g e
  refine (a x 0 0 h.1 g e ?_).1
  intro j k
  rw [zero_smul,zero_smul,zero_add]
  exact h.2 j k

theorem Broken.test (b : Broken B s) :
    KernelTest B s f r ↔ separated B s f r := by
  refine ⟨tested,?_⟩
  intro a z u v hz ef er h
  obtain ⟨x,hx,nx⟩ := b.pole r
  obtain ⟨y,hy,ny⟩ := b.pole f
  have g := functional b.alt hx.1 hz h
  have l := functional b.alt hy.1 hz h
  rw [hx.2,mul_zero,add_zero] at g
  rw [hy.2,mul_zero,zero_add] at l
  have du := (mul_eq_zero.mp g).resolve_right (fun e => nx (a _ hx.1 e hx.2))
  have dv := (mul_eq_zero.mp l).resolve_right (fun e => ny (a _ hy.1 hy.2 e))
  refine ⟨a z ⟨hz,fun i m => ?_⟩ ef er,du,dv⟩
  change (B *ᵥ z) i = 0
  rw [h i m,du,dv,zero_smul,zero_smul,zero_add]
  rfl

omit [DecidableEq V] in
theorem separated.line (a : separated B s f r) (h : flat B s f x) (n : x ≠ 0)
    (m : flat B s f y) : ∃ k : K, y = k • x := by
  have e : r ⬝ᵥ x ≠ 0 := fun z => n (a _ h.1 h.2 z)
  let k := (r ⬝ᵥ y) / (r ⬝ᵥ x)
  have l := m.sub h k
  refine ⟨k,sub_eq_zero.mp (a _ l.1 l.2 ?_)⟩
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ e,sub_self]

omit [DecidableEq V] in
theorem test_swap : KernelTest B s f r ↔ KernelTest B s r f := by
  have one {a c : V → K} (e : KernelTest B s a c) : KernelTest B s c a := by
    intro z u v h x y q
    obtain ⟨n,l,p⟩ := e z v u h y x (by rw [add_comm]; exact q)
    exact ⟨n,p,l⟩
  exact ⟨one,one⟩

def Signal (B : Matrix V V K) (s : Finset V) (f x : V → K) :=
  ∀ r, KernelTest B s f r ↔ r ⬝ᵥ x ≠ 0

theorem signal_of_line (b : Broken B s) (n : flat B s f x) (p : x ≠ 0)
    (a : ∀ y, flat B s f y → ∃ k : K, y = k • x) :
    Signal B s f x := by
  intro r
  rw [b.test]
  refine ⟨fun z v => p (z _ n.1 n.2 v),?_⟩
  intro m y k fy ry
  obtain ⟨c,rfl⟩ := a y ⟨k,fy⟩
  rw [dotProduct_smul,smul_eq_mul] at ry
  rw [(mul_eq_zero.mp ry).resolve_right m,zero_smul]

theorem signal_exists (b : Broken B s) (f : V → K) :
    ∃ x, Signal B s f x ∧ flat B s f x := by
  by_cases e : ∃ r, KernelTest B s f r
  · obtain ⟨r,h⟩ := e
    obtain ⟨x,k,m⟩ := b.pole f
    exact ⟨x,signal_of_line b k m (fun _ => (tested h).line k m),k⟩
  refine ⟨0,fun r => ?_,⟨⟨fun _ _ => rfl,?_⟩,dotProduct_zero _⟩⟩
  · rw [dotProduct_zero]
    exact ⟨fun z => (e ⟨r,z⟩).elim,fun k => (k rfl).elim⟩
  · intro i _
    exact mv_zero _ (fun _ => rfl) _

noncomputable def echo (B : Matrix V V K) (s : Finset V) (f : V → K) : V → K := by
  classical
  exact if b : Broken B s then (signal_exists b f).choose else 0

theorem Broken.signal (b : Broken B s) (f : V → K) : Signal B s f (echo B s f) := by
  rw [echo,dif_pos b]; exact (signal_exists b f).choose_spec.1

theorem Broken.flat (b : Broken B s) (f : V → K) : Arms.flat B s f (echo B s f) := by
  rw [echo,dif_pos b]; exact (signal_exists b f).choose_spec.2

theorem Broken.probe (b : Broken B s) (n : echo B s f ≠ 0) :
    ∃ r, KernelTest B s f r := by
  by_contra! no
  apply n
  ext i
  have := not_not.mp ((not_congr (b.signal f (Star.unitVec K i))).mp (no _))
  simpa using this

theorem Broken.line (b : Broken B s) (n : echo B s f ≠ 0)
    (m : Arms.flat B s f y) : ∃ k : K, y = k • echo B s f := by
  obtain ⟨r,w⟩ := b.probe n
  exact (tested w).line (b.flat _) n m

end FastLDMI.Arms
