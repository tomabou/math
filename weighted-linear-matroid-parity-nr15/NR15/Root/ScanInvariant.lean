import NR15.Root.RangeCode

/-! The certificate for a completed interval search. A child
touches only addresses strictly larger than its parent's address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]
  {A : Grid F} {U V W : Finset ℕ} {D : Slices} {s u z : Work} {x : Job F}
  {i j k v B h : ℕ} {r q b : Index}

structure Ready (x : Job F) (A : Grid F) (U : Finset ℕ) (D : Slices) : Prop where
  shape : Valid x.1.1 D
  norm : ∀ v ∈ nodes (span x), Norm A U (D v) (value x v)
  left : src x ∈ U
  right : dst x ∈ U
  nz : factor x ≠ 0
  bound : U.card ≤ cap x

def score (x : Job F) (A : Grid F) (D : Slices) (v : ℕ) :=
  delta A (src x) (dst x) (factor x) (D v)

def clock (x : Job F) (k : ℕ) := Engine.time (cap x) k

@[simp] theorem clock_zero (x : Job F) : clock x 0 = 0 := by simp [clock,Engine.time]
theorem clock_add (x : Job F) (i j : ℕ) : clock x (i+j) = clock x i + clock x j := by
  simp [clock,Engine.time,Nat.mul_add]

def Lower (v : ℕ) (s : Work) (r : Index) (u : Work) (q : Index) :=
  ∀ k < v, u.1 k = s.1 k ∧ q k = r k ∧ u.2.1 k = s.2.1 k

theorem Lower.same (v : ℕ) (s : Work) (r : Index) : Lower v s r s r :=
  fun _ _ => ⟨rfl,rfl,rfl⟩

theorem Lower.trans (p : Lower v s r u q) (g : Lower k u q z b)
    (a : v ≤ k) : Lower v s r z b := by
  intro j m
  obtain ⟨e,f,l⟩ := p j m
  obtain ⟨i,t,d⟩ := g j (by omega)
  exact ⟨i.trans e,t.trans f,d.trans l⟩

structure Answer (x : Job F) (A : Grid F) (U : Finset ℕ) (D : Slices)
    (s : Work) (r : Index) (v h : ℕ) (z : Work) (b : Index) (k : ℕ) : Prop where
  bank : Certified A U D (span x) z.1 b
  leaves : Lower v s r z b
  output : Emits (limit x) s.2.2 z.2.2 (score x A D v)
  walk : Walk step (start x s v) (done x z v) (clock x k) k
  cost : k + 4*cells U (span x) b ≤ 1 + 4*cells U (span x) r +
    4*h*(z.2.2.1 - s.2.2.1)

def Request (x : Job F) (s : Work) (r : Index) (v : ℕ) :=
  enter x s v (r v (src x)) (r v (dst x))

theorem Ready.step (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (a : Bool) (t : a = true ∨ v ≠ 1) :
    RangeCheck.step (x,s,v,a) (if a then Request x s r v else leave x s v) (clock x 1) := by
  have h := (g.ok _ m).good
  have u : test (x,s,v,a) = true := by simp [test,t]
  have w : (logFactor (cap x):ℝ) ≤ clock x 1 := by simp [clock,Engine.time,ticks]
  exact ⟨u,Engine.time_pos _ (by decide),_,_,⟨_,_,h,d.left,rfl,d.bound,w⟩,
    ⟨_,_,h,d.right,rfl,d.bound,w⟩,rfl⟩

theorem Ready.enter (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) :
    RangeCheck.step (start x s v) (Request x s r v) (clock x 1) :=
  d.step g m true (Or.inl rfl)

theorem Ready.leave (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (n : v ≠ 1) :
    RangeCheck.step (done x s v) (RangeCheck.leave x s v) (clock x 1) :=
  d.step g m false (Or.inr n)

theorem Ready.check (d : Ready x A U D) (g : Certified A U D (span x) s.1 r)
    (m : v ∈ nodes (span x)) (p : r v (src x) = r v (dst x)) :
    EqOn A (D v) (src x) (dst x) (factor x) ↔ agree x v = true := by
  rw [agree,decide_eq_true_eq]
  exact (d.norm _ m).test d.left d.right d.nz ((g.ok v m).trueEq _ d.left _ d.right p)

theorem Ready.atLeaf (d : Ready x A U D) (m : v ∈ nodes (span x)) (p : span x ≤ v) :
    EqOn A (D v) (src x) (dst x) (factor x) ↔ agree x v = true := by
  rw [agree,decide_eq_true_eq]
  have u := d.norm _ m
  refine ⟨u.2 _ d.left _ d.right _ d.nz,?_⟩
  intro h
  have r₀ := d.shape.last v m p
  by_cases b : value x v (src x) = 0
  · have f := h.trans (by rw [b,mul_zero])
    exact fun y w => by rw [(u.1 _ d.right).mp f _ w,(u.1 _ d.left).mp b _ w,mul_zero]
  have n : value x v (dst x) ≠ 0 := h.symm ▸ mul_ne_zero d.nz b
  obtain ⟨k,e,k₀⟩ := not_forall.mp (mt (u.1 _ d.left).mpr b) |>.imp
    fun _ q => not_forall.mp q
  obtain ⟨j,c,j₀⟩ := not_forall.mp (mt (u.1 _ d.right).mpr n) |>.imp
    fun _ q => not_forall.mp q
  have y (a) (v₀ : a ∈ D v) : a = pos x v - 1 := by
    rw [r₀,leaf] at v₀
    split at v₀
    · simp at v₀
    exact mem_singleton.mp v₀
  have je : j = k := (y j c).trans (y k e).symm
  subst j
  refine ((u.test d.left d.right d.nz ?_)).mpr h
  exact ⟨_,div_ne_zero j₀ k₀,fun i p => by
    rw [(y i p).trans (y k e).symm,div_mul_cancel₀ _ k₀]⟩

end NR15.Root.DNS.RangeCheck
