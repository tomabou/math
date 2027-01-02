import NR15.Shear.Chart

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shear

open NR53 Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X : Type}
  {T : ι → ℝ} {i j k t u v b n c p : ℕ} {δ : ℝ}
variable {x : Chart F} {q : Grid ℤ} {A : Grid F}

theorem Marks.span (d : Marks x q) (h : i < size x) (e : t ≤ len x)
    (a : prev x i t ≤ b) (c : b ≤ u) (f : u ≤ t) : q u i = q b i := by
  induction u, c using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    have w : u < t := f
    rw [d.fixed u (w.trans_le e) _ h ((prev_spec x i t).2.2 _ (a.trans hu) w)]
    exact ih w.le

def live (x : Chart F) (i b t : ℕ) :=
  decide (b ≤ t) && !(decide (coef x i t = 0))
def events (x : Chart F) (i b t : ℕ) := enumerate (live x i b) t

theorem mem_live : live x i b t ↔ b ≤ t ∧ coef x i t ≠ 0 := by
  simp [live]

theorem Ready.length (d : Ready x n c p) (h : i < size x) (e : t ≤ len x) :
    (events x i (prev x i t) t).1 ≤ c+p := by
  obtain ⟨q,w⟩ := d.prices
  let b := prev x i t
  rw [events,Windows.list_card (enumerate_spec ..)]
  refine le_trans (card_le_card ?_) (d.depth (q b i))
  intro u m
  obtain ⟨a,r⟩ := Windows.mem_group.mp m
  obtain ⟨s,r⟩ := mem_live.mp r
  have z := w.support u (a.trans_le e) i h r
  rw [w.span h e (le_refl _) s a.le] at z
  exact Windows.mem_group.mpr ⟨a.trans_le e,z⟩

def Correct (x : Chart F) (A : Grid F) (t : ℕ) :=
  ∀ u < t, ∀ j < cols x, A u j = step x u (tip x u) j

theorem at_succ (x : Chart F) (i j t : ℕ) : step x (t+1) i j =
    step x t i j + coef x i t * step x t (tip x t) j := rfl

theorem base_eq (d : Regular x) (a : Correct x A t)
    (e : t ≤ len x) (h : j < cols x) : step x (prev x i t) i j =
    if prev x i t = 0 then old x i j else A (prev x i t - 1) j := by
  have p := prev_spec x i t
  cases eq : prev x i t with
  | zero => rfl
  | succ b =>
    have f : b < t := by have := p.1; omega
    have g := p.2.1 b eq
    rw [at_succ, ← g,d.diag b (f.trans_le e),zero_mul,add_zero]
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,a b f j h]


end NR15.Shear
