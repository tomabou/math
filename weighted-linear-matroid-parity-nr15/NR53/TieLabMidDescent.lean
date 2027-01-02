import NR53.TieLabMidStack
import NR53.InitLabPeriodPath

/-! The cursor records a single old level for every current cell and its entire prefix of old labels. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {R T : ℕ}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}
variable {r : Layer F n} {h' : Fin n → Pile F} {w : Fin n → Bool}
  {D₀ : Plate F n} {P₁ : FamilyOut F (Fin n)} {m : ℕ}
variable {a k₀ : ℕ} {v v' : Grid F} {e : Segment} {y₀ y₁ : Atlas F}
  {z₀ : Cabinet F} {ξ ξ' : ℕ → Fin n → F}
  {book book' : Mem Segment}
variable {S : Outline F n} {f₀ : Fin n → ℕ}
open Phys.Bands Branched.Rescan
variable {δ δ' : Fin n → ℕ} {x₀ x₁ : Pencil F}

structure Cursor (z : Cabinet F) (T : ℕ) (g : Fin n → Fin n) (h : Fin n → Pile F)
    (f δ : Fin n → ℕ) : Prop where
  remaining : ∀ i, f i + Period.pathLength (z.2 i.val) (δ i) = T
  bounded : ∀ i, δ i ≤ Level.depth z i.val
  past : ∀ i, h i = Level.past z (δ i) i
  label : ∀ i, (g i).val = Level.label z i.val (δ i)
  common : ∀ i j, g i = g j → f i = f j ∧ δ i = δ j ∧
    ∀ d ≤ δ i, Level.label z i.val d = Level.label z j.val d

theorem Cursor.start (u : Proper n z) (T : ℕ) :
    Cursor z T (currentPin n z) (piles n z) (fun _ => T) (fun _ => 0) := by
  refine ⟨fun i => by simp,fun _ => Nat.zero_le _,fun _ => rfl,?_,?_⟩
  · intro i
    exact (u i).symm
  intro i j e
  refine ⟨rfl,rfl,fun d l => ?_⟩
  rw [Nat.eq_zero_of_le_zero l]
  exact (u i).trans ((congrArg Fin.val e).trans (u j).symm)

def limit (z : Cabinet F) (T : ℕ) (i : Fin n) (a : ℕ) :=
  a ≤ Level.depth z i.val ∧ Period.pathLength (z.2 i.val) a ≤ T

def reaches (z : Cabinet F) (T k : ℕ) (δ : Fin n → ℕ) :=
  ∀ i d, limit z T i d → min k d ≤ δ i

/-! Whenever a desired level is in range and not yet reached, the next old edge is affordable. -/
theorem Cursor.can (a : Cursor z T g h f₀ δ) (v : Roots root g color p h K M)
    (u : limit z T i m) (e : δ i < m) : 0 < (h i).1 ∧ (h i).1 ≤ f₀ i := by
  have y := a.remaining i
  have l := (Period.path_mono (z.2 i.val) (Nat.succ_le_of_lt e)).trans u.2
  rw [Period.path_next,Period.length_past z i,← a.past] at l
  have w := Nat.lt_of_lt_of_le e u.1
  have f : (h i).2.1 ≠ 0 := by rw [a.past,Level.past_depth];omega
  exact ⟨Nat.pos_of_ne_zero (mt (v.valid i).head.mp f),by omega⟩

def progress (r : Layer F n) (δ : Fin n → ℕ) (i : Fin n) :=
  if r.hours i = 0 then δ i else δ i + 1

def balance (r : Layer F n) (f : Fin n → ℕ) (i : Fin n) := f i - r.hours i

theorem progress_ge (i : Fin n) : δ i ≤ progress r δ i := by
  unfold progress
  split <;> omega

theorem next_bounded (a : Cursor z T g h f₀ δ) (v : Roots root g color p h K M)
    (b : Bool) (i : Fin n) : (nextLayer v b f₀).hours i ≤ f₀ i := by
  rw [next_rule v b f₀ _ (a.common _ _ (v.fixed i)).1]
  split
  next e => exact e.2.2
  exact Nat.zero_le _

/-! The allowance, old stack and old pin read by the pass describe one exact old depth. -/
theorem Division.at_step (d₀ : Division r h h') (a : Cursor z T r.top h f₀ δ)
    (i : Fin n) (m : r.hours i ≤ f₀ i) :
    balance r f₀ i + Period.pathLength (z.2 i.val) (progress r δ i) = T ∧
    progress r δ i ≤ Level.depth z i.val ∧
    h' i = Level.past z (progress r δ i) i ∧
    (r.child i).val = Level.label z i.val (progress r δ i) := by
  by_cases b : r.hours i = 0
  · obtain ⟨y,e,_⟩ := drop_closed d₀ _ b
    rw [balance,b,Nat.sub_zero,progress,ite_eq_left b,y,e]
    exact ⟨a.remaining i,a.bounded i,a.past i,a.label i⟩
  obtain ⟨y,e,v,q⟩ := drop_open d₀ _ b
  rw [progress,ite_eq_right b]
  refine ⟨?_,?_,?_,?_⟩
  · rw [balance,Period.path_next,Period.length_past z i,← a.past]
    have l := a.remaining i
    omega
  · rw [a.past,Level.past_depth] at q;omega
  · rw [e,a.past,Level.past_lower];rfl
  rw [← Level.next_label,← a.past,v]

/-! All axes of a lower cell inherit the same path of old labels, even for an unchanged parent. -/
theorem Division.next_cursor (d₀ : Division r h h') (a : Cursor z T r.top h f₀ δ)
    (m : ∀ i, r.hours i ≤ f₀ i) :
    Cursor z T r.child h' (balance r f₀) (progress r δ) := by
  have y := fun i => d₀.at_step a i (m i)
  refine ⟨fun i => (y i).1,fun i => (y i).2.1,fun i => (y i).2.2.1,
    fun i => (y i).2.2.2,?_⟩
  intro i j e
  have w := r.sub i j e
  obtain ⟨u,l,v⟩ := a.common _ _ w
  have t : progress r δ i = progress r δ j := by rw [progress,progress,r.equal _ _ w,l]
  refine ⟨by rw [balance,balance,r.equal _ _ w,u],t,?_⟩
  intro d k
  by_cases f : d ≤ δ i
  · exact v _ f
  have s : progress r δ i ≤ δ i+1 := by unfold progress; split <;> omega
  have c : d = progress r δ i := by omega
  rw [c,← (y i).2.2.2,t,← (y j).2.2.2,e]

/-! An affordable descent either advances or keeps the pivot for the opposite phase. -/
def Advanced (z : Cabinet F) (T : ℕ) (color : Fin n → Bool) (b : Bool)
    (δ δ' : Fin n → ℕ) (g g' : Fin n → Fin n) :=
  ∀ i d, limit z T i d → δ i ≤ δ' i ∧
    (δ i < d → δ' i = δ i → g' i = g i ∧ color (g i) ≠ b)

theorem Cursor.advance (a : Cursor z T g h f₀ δ) (v : Roots root g color p h K M)
    (b : Bool) :
    let r := nextLayer v b f₀
    Advanced z T color b δ (progress r δ) g r.child := by
  intro r i d e
  refine ⟨progress_ge _,?_⟩
  intro m u
  have y : r.hours i = 0 := by
    by_contra w
    rw [progress,ite_eq_right w] at u
    omega
  have c := a.can v e m
  have d₀ := divide v (scheduled_select h g color b f₀)
  refine ⟨(drop_closed (r:=r) d₀ i y).1,fun t => ?_⟩
  dsimp only [r] at y
  rw [next_rule v b f₀ _ (a.common _ _ (v.fixed i)).1,ite_eq_left ⟨t,c⟩] at y
  exact c.1.ne' y

/-! Two consecutive colors advance every path still short of its affordable witness. -/
section
variable {δ'' : Fin n → ℕ} {g' g'' : Fin n → Fin n}

theorem both (m : reaches z T R δ)
    (a : Advanced z T color false δ δ' g g')
    (b : Advanced z T color true δ' δ'' g' g'') :
    reaches z T (R+1) δ'' := by
  intro i d y
  have r := m i d y
  obtain ⟨w,u⟩ := a i d y
  obtain ⟨q,v⟩ := b i d y
  by_contra! k
  obtain ⟨t,e⟩ := u (by omega) (by omega)
  have h := (v (by omega) (by omega)).2
  rw [t] at h
  cases l : color (g i) <;> contradiction

theorem reached (d : reaches z T T δ) (v : TrueDepth (z.2 i.val)) (y : limit z T i m) :
    m ≤ δ i := by
  have u := d i m y
  rwa [min_eq_right ((Period.depth_bound v y.1).trans y.2)] at u

end

/-! The present component of any observed axis lies inside the witnessed small cell. -/
def VisibleAt (z : Cabinet F) (γ : Fin n → Bool) (T a : ℕ) (i : Fin n) :=
  ∃ d, ∃ j : Fin n, i ∈ Level.cell z d j ∧ Period.pathLength (z.2 i.val) d ≤ T ∧
    (Bands.rows γ (Level.cell z d j)).card ≤ a

theorem Cursor.interior (s : Cursor z T g h f₀ δ) (v : TrueDepth (z.2 i.val))
    (d : reaches z T T δ) (e : i ∈ Level.cell z m j)
    (p : Period.pathLength (z.2 i.val) m ≤ T) :
    {k | g k = g i} ⊆ Level.cell z m j := by
  have q := reached d v (m:=m) ⟨e.1,p⟩
  intro k t
  obtain ⟨_,b,c⟩ := s.common k i t
  have y : m ≤ δ k := by rw [b];exact q
  exact ⟨y.trans (s.bounded k),(c _ y).trans e.2⟩

theorem Cursor.visible (s : Cursor z T g h f₀ δ) (v : TrueDepth (z.2 i.val))
    (d : reaches z T T δ) (e : VisibleAt z color T a i) :
    (Bands.rows color {k | g k = g i}).card ≤ a := by
  obtain ⟨_,_,y,u,c⟩ := e
  exact (Finset.card_le_card (Bands.rows_sub (s.interior v d y u))).trans c

/-! The descent invariant keeps a physical dictionary, a cursor, and the verified inverse traversal. -/
def Observing (z : Cabinet F) (T R : ℕ) (S : Outline F n)
    (root : Fin n → Fin n) (J : Matrix (Fin n) (Fin n) F)
    (x : Pencil F) (δ : Fin n → ℕ) (g : Fin n → Fin n) :=
  ∃ p h K M f, Pencil.LoadedAt x g (shade n z) p h f ∧
    Roots root g (shade n z) p h K M ∧ Cursor z T g h f δ ∧
    Uncut.change K M = J ∧ startPrices h g p = leafPrice n z ∧
    Resume S (shade n z) T R x.saved (Pencil.vectors n x) g p h K

def initial (n : ℕ) (z : Cabinet F) (K : Matrix (Fin n) (Fin n) F) : Outline F n :=
  ⟨currentPin n z,evalAt n z.1.1.1.2,piles n z,K⟩

theorem observe_start (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (T : ℕ) : Observing z T 0 (initial n z K) root (Uncut.change K M)
      (Pencil.seed z T) (fun _ => 0) (currentPin n z) :=
  ⟨_,_,_,_,_,Pencil.prepared q u T,b,Cursor.start u T,rfl,rfl,
    Resume.start _ _ _ _ (initial n z K)⟩

/-! Opening one phase advances the physical forest and the entire verified correction map. -/
set_option maxHeartbeats 1100000 in
theorem Observing.further (l : Observing z T R S root J x₀ δ g) (b : Bool) :
    ∃ δ' g', Observing z T (R+1) S root J (x₀.take b R) δ' g' ∧
      Advanced z T (shade n z) b δ δ' g g' := by
  obtain ⟨p,h,K,M,f,u,v,c,m,e,q⟩ := l
  let r := nextLayer v b f
  let h' := dropPile (scheduled h (shade n z) b f) h g
  have y : Division r h h' := divide v (scheduled_select h g (shade n z) b f)
  obtain ⟨v',_,t⟩ := y.refine v
  have a : ∀ i, r.hours i ≤ f i := next_bounded c v b
  have w (i : Fin n) : r.hours i ≤ T := by
    have := c.remaining i
    exact (a i).trans (by omega)
  exact ⟨progress r δ,r.child,⟨r.price,h',_,_,balance r f,u.next v b R,v',
    y.next_cursor c a,t.trans m,y.origin.trans e,u.advance v q b w⟩,c.advance v b⟩

/-! Every pair of phases gains one affordable depth in all pending branches. -/
theorem Observing.round (l : Observing z T (2*R) S root J x₀ δ g)
    (c : reaches z T R δ) :
    ∃ δ' g', Observing z T (2*(R+1)) S root J ((x₀.take false (2*R)).take true (2*R+1)) δ' g' ∧
      reaches z T (R+1) δ' := by
  obtain ⟨_,_,a,u⟩ := l.further false
  obtain ⟨_,_,b,v⟩ := a.further true
  rw [Nat.mul_succ]
  exact ⟨_,_,b,both c u v⟩

theorem observe_prefix (q : (Repair.printed z).1.1 = n) (u : Proper n z)
    (b : Roots root (currentPin n z) (shade n z) (evalAt n z.1.1.1.2) (piles n z) K M)
    (T R : ℕ) :
    ∃ δ g, Observing z T (2*R) (initial n z K) root (Uncut.change K M)
      (Pencil.passes z T R) δ g ∧ reaches z T R δ := by
  induction R with
  | zero => exact ⟨_,_,observe_start q u b T,fun _ _ _ => by simp⟩
  | succ k ih =>
    obtain ⟨_,_,a,y⟩ := ih
    exact a.round y

/-! A view of just the prices, stacks and pins suffices for the lower local solver. -/
namespace Pencil

def cabinet (x : Pencil F) : Cabinet F :=
  (((((x.dims,x.pin,(fun _ _ => 0),fun _ => 0),x.price),0,0,fun _ => 0),0,fun _ _ => 0),
    x.stack)

theorem LoadedAt.proper (t : LoadedAt x₀ g color p h f₀) : Proper n x₀.cabinet := by
  intro i
  change x₀.pin i.val = (head n x₀ i).val
  rw [t.pin_eq,t.pin i]

theorem pass_dims (z : Cabinet F) (T R : ℕ) :
    (passes z T R).dims = (Repair.printed z).1 := by
  induction R with
  | zero => rfl
  | succ R ih => exact ih

end Pencil

end NR53.Repair.Actual.Middle
