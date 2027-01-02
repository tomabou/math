import NR15.Flag.LeafLaneRule
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look

/-! A static test on the old forest. Only levels reachable within the remaining number of strictly positive steps matter. The two tests separate construction of the order from selection of the pivot. -/
section
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}


def LocalRank (base : Mem ℕ) (pivot : Bool) (s : Fin n → ℤ) (h : Fin n → Pile F)
    (L : Set (Fin n)) (j : Fin n) :=
  ∀ k, k ∈ childAt h L k → L.ncard < 2*(childAt h L k).ncard →
    (1 < L.ncard → (h k).2.1 ≠ 1) → ∀ i ∈ childAt h L k,
    (pivot = false → ∀ a ∈ L, base i.val ≤ base a.val → a ∈ childAt h L k) ∧
    (pivot = true → j ≠ i → s j = s i → (Pile.top (h i)).2.2.1 ≠ 0 →
      j ∈ childAt h L k ∧ (k = j ∨ base i.val < base j.val))

def Advised (base : Mem ℕ) (pivot : Bool) :
    ℕ → (Fin n → ℤ) → (Fin n → Pile F) → Set (Fin n) → Fin n → Prop
  | 0,_,_,_,_ => True
  | t+1,p,h,L,j => 0 < (h j).1 →
      LocalRank base pivot (rewind p h j) h L j ∧
      ∀ k, k ∈ childAt h L k → Advised base pivot t (rewind p h j) (lower h) (childAt h L k) k

theorem Advised.empty (e : (h j).1 = 0) : Advised base pivot t p h L j := by
  cases t <;> simp [Advised,e]

theorem Advised.reduce (a : Advised base pivot (t+1) p h L j) :
    Advised base pivot t p h L j := by
  induction t generalizing p h L j with
  | zero => trivial
  | succ t ih =>
    intro l
    exact ⟨(a l).1,fun k v => ih ((a l).2 k v)⟩


theorem LocalRank.move (a : LocalRank base pivot p h L j) (u : j ∈ L)
    (d : ∀ i ∈ L, (h i).2 = (f i).2) (s : ∀ i ∈ L, p i = q i) :
    LocalRank base pivot q f L j := by
  intro k b l z₀ i g
  rw [← moved_child d] at b l g ⊢
  have z := a k b l (by rw [d _ b.1];exact z₀) i g
  rw [s _ u,s _ g.1,show Pile.top (h i) = Pile.top (f i) by simp only [Pile.top,d _ g.1]] at z
  exact z

/-! The order tests use the original prices, so shortening a live branch does not change the tests at that branch or below it. -/
theorem Advised.move (a : Advised base pivot t p h L j) (u : j ∈ L)
    (d : ∀ i ∈ L, h i = f i) (s : ∀ i ∈ L, p i = q i) :
    Advised base pivot t q f L j := by
  induction t generalizing p h q f L j with
  | zero => trivial
  | succ t ih =>
    have e (i) (l : i ∈ L) : (h i).2 = (f i).2 := congrArg Prod.snd (d i l)
    have g (i) (l : i ∈ L) : rewind p h j i = rewind q f j i := by
      simp only [rewind,stretch,s i l,d j u]
    intro l
    rw [← d j u] at l
    refine ⟨(a l).1.move u e g,?_⟩
    intro k c
    rw [← moved_child e] at c ⊢
    exact ih ((a l).2 k c) c (fun i r => by simp only [lower,d i r.1]) (fun i r => g i r.1)

theorem Advised.slide (a : Advised base pivot t p h L j) (u : j ∈ L)
    (d : ∀ i ∈ L, (h i).2 = (f i).2) (l : 0 < (f j).1 → 0 < (h j).1)
    (s : 0 < (f j).1 → ∀ i ∈ L, rewind p h j i = rewind q f j i) :
    Advised base pivot t q f L j := by
  cases t with
  | zero => trivial
  | succ t =>
    intro y
    refine ⟨(a (l y)).1.move u d (s y),?_⟩
    intro k c
    rw [← moved_child d] at c ⊢
    exact ((a (l y)).2 k c).move c
      (fun i r => by simp only [lower,Pile.pop,Pile.top,d i r.1]) (fun i r => s y i r.1)

def FitsAt (n : ℕ) (x : Cabinet F) (base : Mem ℕ) (pivot : Bool) (t : ℕ) :=
  ∀ i : Fin n, Advised base pivot t (evalAt n x.1.1.1.2) (piles n x)
    {l | currentPin n x l = currentPin n x i} (currentPin n x i)

theorem FitsAt.flat {x : Cabinet F} (e : ∀ i : Fin n, (piles n x i).1 = 0) :
    FitsAt n x base pivot t := fun _ => Advised.empty (e _)

/-! Before and after opening, a nongrowing group is exactly one of the physical groups. Centers and whole sets agree. -/
section
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)

section

include w


def FitsFirst (base : Mem ℕ) (pivot : Bool) (t : ℕ) :=
  ∀ i : Fin n, w.guide.stage.level i ≠ 2 →
    Advised base pivot t (evalAt n x.1.1.1.2) (piles n x) (w.groupOf i) (w.guide.stage.pin i)


theorem fits_first (a : FitsAt n x base pivot t) : w.FitsFirst base pivot t := by
  intro i l
  obtain ⟨f,r⟩ := w.group_old l
  have y := a i
  simp only [(printed w.state.root.data).1,home_iff] at y
  rw [f,r]; exact y


end
end
end
end NR53.Front.Look
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)

section

include w

variable (s : w.FitsFirst base pivot (t+1)) (a : w.opening (w.parts.ofAxis i))
include s a

theorem open_advised :
    Advised base pivot t (evalAt n (hopBack x).1.1.1.2) (piles n (hopBack x))
      (w.splitOf i) (w.peel.pin i) := by
  have c := w.unseal_head a
  have b := (s i (by rw [w.shortening i a]; decide) a.2.1).2 _ c
  rw [w.unseal_part a] at b c
  have p : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [p]
  exact b.move c
    (fun j e => (w.unseal_data a (w.within_group e)).2.2.symm)
    (fun j e => w.unseal_price a (w.within_group e))

theorem open_precedence (m : w.vital i) :
    (pivot = false → ∀ l ∈ w.groupOf i, base i.val ≤ base l.val → w.peel.pin l = w.peel.pin i) ∧
    (pivot = true → w.guide.velocity i = 1 →
      w.price (w.guide.stage.pin i) = w.price i → w.peel.coeff i ≠ 0 →
      w.peel.pin i = w.peel.pin (w.guide.stage.pin i) ∧
      (w.peel.pin i = w.guide.stage.pin i ∨ base i.val < base (w.guide.stage.pin i).val)) := by
  have b := (s i (by rw [w.shortening i a]; decide) a.2.1).1 _ (w.unseal_head a)
  rw [w.unseal_part a] at b
  have y : i ∈ w.groupOf i := rfl
  have g := b (w.major_count m.1) (by rw [w.group_count];exact m.2) i rfl
  rw [w.unseal_price a (w.group_pin i),w.unseal_price a y,(w.unseal_data a y).2.1] at g
  refine ⟨g.1,?_⟩
  intro e l u d
  have z : w.guide.stage.pin i ≠ i := by
    intro q
    rw [w.guide.speed,w.shortening i a,q] at l
    simp at l
  obtain ⟨f,r⟩ := g.2 e z u d
  exact ⟨Eq.symm f,r⟩

end

/-! The price change cancels the decrease in length. A dormant or shortening group that stays closed retains its static certificate. -/
section

include w

theorem held_advised (s : w.FitsFirst base pivot (t+1)) (l : w.guide.stage.level i ≠ 2)
    (m : ¬ w.opening (w.parts.ofAxis i)) :
    Advised base pivot t (evalAt n (hopBack x).1.1.1.2) (piles n (hopBack x))
      (w.splitOf i) (w.peel.pin i) := by
  obtain ⟨a,b⟩ := w.hold_part m
  have p : evalAt n (hopBack x).1.1.1.2 = w.price := w.priced
  rw [a,b,p]
  have u := w.group_pin i
  have f := w.hold_stack m u
  rw [w.cold_store (by rwa [w.guide.stage.common]),w.guide.stage.common] at f
  refine (s i l).reduce.slide u ?_ ?_ ?_
  · intro j e
    rw [w.hold_stack m e,w.cold_tail (by rwa [w.group_level e])]
  · rw [f];split <;> simp [Pile.resize]
    omega
  intro y j e
  by_cases z : w.guide.stage.level i = 1
  · rw [ite_eq_left z] at f
    rw [f] at y
    simp only [Pile.resize] at y
    have h : elapsed x ≤ (piles n x (w.guide.stage.pin i)).1 := by omega
    rw [rewind,rewind,f]
    simp only [Pile.resize,Nat.cast_sub h,stretch,w.cold_charge z e]
    split <;> omega
  have b₁ := w.guide.stage.max i
  have b₂ : w.guide.stage.level i = 0 := by omega
  rw [ite_eq_right z] at f
  simp only [rewind,f,stretch,price,Guide.advance,w.guide.speed,w.group_level e,b₂]
  simp

end

/-! Only a static order on the forest at entry must be supplied. No priority assumptions on later guide choices are needed. -/
section

include w

include v in
theorem fits_next (s : w.FitsFirst base pivot (t+1)) : v.FitsFirst base pivot t := by
  intro i l
  obtain ⟨e,b⟩ := w.next_group v l
  rw [e,b]
  by_cases a : w.opening (w.parts.ofAxis i)
  · exact w.open_advised s a
  exact w.held_advised s (mt (w.grows v i) l) a

omit w in
def FitsSteps {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
    (w : Look R x P) (base : Mem ℕ) : ℕ → Prop
  | 0 => True
  | k+1 => w.FitsOrder base ∧ ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
      FitsSteps y base k
termination_by k => k


theorem fits_mono {i j : ℕ} (h : w.FitsSteps base i) (l : j ≤ i) :
    w.FitsSteps base j := by
  induction j generalizing U H D R x P i with
  | zero => rw [FitsSteps]; trivial
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [FitsSteps] at h ⊢
      exact ⟨h.1,fun y => ih y (h.2 y) (Nat.le_of_succ_le_succ l)⟩


theorem fits_steps (b : Numbering n base)
    (s : ∀ u, w.FitsFirst base u t) : w.FitsSteps base t := by
  induction t generalizing U H D R x P with
  | zero => rw [FitsSteps];trivial
  | succ t ih =>
    rw [FitsSteps]
    refine ⟨⟨b.inj,b.bound,?_,?_⟩,fun v => ih v (fun u => w.fits_next v (s u))⟩
    · intro i j a e m l
      exact ((w.open_precedence (s false) a m).1 rfl j e.symm l).symm
    · intro i a m
      exact (w.open_precedence (s true) a m).2 rfl

theorem seed_steps (b : Numbering n base) (d : FitsAt n x base false t)
    (e : FitsAt n x base true t) : w.FitsSteps base t := by
  apply w.fits_steps b
  intro u
  cases u
  · exact w.fits_first d
  · exact w.fits_first e

end

end NR53.Front.Look

