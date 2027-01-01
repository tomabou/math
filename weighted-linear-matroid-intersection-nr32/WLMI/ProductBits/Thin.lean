import WLMI.ProductBits.Chain
import WLMI.Products.PoweredCorrect

/-!
# All intermediate vectors of the two rectangular product programs

These are the actual addressed maps and data of `Power.calcLeft` and
`Power.calcRight`. Each trace has a common denominator. No assumption of
distinct letters, correct dimensions, sparsity, or a successful formula
test is used. Validation permits a smaller bound on the completed output.
-/
noncomputable section
namespace WLMI.ProductBits
open WLMI.PivotBits WLMI.Height WLMI.Design WLMI.Design.Power
variable {K : Type} [Field K] {P N H M d i j m n w x y z R a b c : ℕ}
    {g : Gauge K} {v u : Vec K P} {X : Tab K m n} {p : Recipe K N}

theorem turn_height (hx : Table g (Matrix.of X) b) :
    Table g (Matrix.of (Power.turn X)) b := by
  obtain ⟨e,he,hb,h⟩ := hx
  exact ⟨e,he,hb,fun i j => h j i⟩

theorem place_height (P x y H M j d : ℕ) (hx : Table g (Matrix.of X) b) :
    Joint g (Entries (place P x y H M j d X)) b := by
  obtain ⟨e,he,hb,h⟩ := hx
  refine ⟨e,he,hb,?_⟩
  rintro _ ⟨q,rfl⟩
  unfold place load readTab
  split_ifs <;> first | exact h _ _ | rw [mul_zero]; exact g.zero _

theorem undo_height (m n : ℕ) (hp : 0 < P) (x y H M j d : ℕ) (hv : Joint g (Entries v) b) :
    Table g (Matrix.of (undo (m:=m) (n:=n) hp x y H M j d v)) b := by
  obtain ⟨e,he,hb,h⟩ := hv
  exact ⟨e,he,hb,fun i j => h _ ⟨_,rfl⟩⟩

theorem pointwise (hv : Joint g (Entries v) b) (hu : Joint g (Entries u) c)
    {w : Vec K P} (h : ∀ i, ∃ q r, w i = v q*u r) :
    Joint g (Entries w) (b+c+g.loss) := by
  obtain ⟨e,he,heb,he'⟩ := hv
  obtain ⟨f,hf,hfc,hf'⟩ := hu
  refine ⟨e*f,mul_ne_zero he hf,g.times heb hfc,?_⟩
  rintro _ ⟨i,rfl⟩
  obtain ⟨q,r,ht⟩ := h i
  rw [ht,mul_mul_mul_comm]
  exact g.times (he' _ ⟨q,rfl⟩) (hf' _ ⟨r,rfl⟩)


theorem enclosed_height (hp : 0 < P) (i j : ℕ)
    (hv : Joint g (Entries v) b) (hu : Joint g (Entries u) c) :
    Joint g (Entries (enclosed hp i j v u)) (b+c+g.loss) :=
  pointwise hv hu (fun _ => ⟨_,_,rfl⟩)

theorem exposed_height (hp : 0 < P) (i j : ℕ)
    (hv : Joint g (Entries v) b) (hu : Joint g (Entries u) c) :
    Joint g (Entries (exposed hp i j v u)) (b+c+g.loss) :=
  pointwise hv hu (fun _ => ⟨_,_,rfl⟩)

variable [DecidableEq K]

def Contract (hp : 0 < P) (i j : ℕ) (v u : Vec K P) :=
  Signal hp (enclosed hp i j v u) (columns P j (units K P j))

def charge (g : Gauge K) (P b c : ℕ) :=
  b+c+g.loss+(P+1)*(0+g.loss+1)

theorem contract_height (hp : 0 < P) (i j : ℕ)
    (hv : Joint g (Entries v) b) (hu : Joint g (Entries u) c) :
    Joint g (Contract hp i j v u) (charge g P b c) := by
  have hc : Joint g (fun x : K => x=1) 0 := by
    refine ⟨1,one_ne_zero,g.one,?_⟩
    rintro _ rfl; rw [one_mul]; exact g.one
  exact signal_height hp (enclosed_height hp i j hv hu) hc (columns_ok j)

theorem together_height {hp : 0 < P} (hh : Joint g (Contract hp i j v u) b) :
    Joint g (Entries (togetherVec hp i j v u)) b := by
  apply hh.sub
  rintro _ ⟨q,rfl⟩; exact Signal.returned q

/-- All field work in the three maps and the contracted products. -/
def LeftTrace (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ) (p : Recipe K N)
    (X : Tab K m n) (Y : Tab K n w) (x : K) :=
  let H := p.1.2.2
  let A := place P p.1.1 p.1.2.1 H (i*j) j d X
  let B := place P p.1.2.1 z H j 1 d Y
  let U := amplify hn hp H (i*j) R d p.2.1 A
  let V := dense hn hp H j d p.2.2.1 B
  ((During hn hp H (i*j) R d p.2.1 A x ∨ During hn hp H j 1 d (fun _ => p.2.2.1) B x) ∨
    Contract hp i j U V x) ∨
    During hn hp H i 1 d (fun _ => Power.turn p.2.2.2) (togetherVec hp i j U V) x

def leftCost (g : Gauge K) (N P R d a b c : ℕ) :=
  let u := mapCost g N R d a b
  let v := mapCost g N 1 d a c
  let t := charge g P u v
  u+v+g.loss+t+g.loss+mapCost g N 1 d a t+g.loss

theorem left_height (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ) {Y : Tab K n w}
    (ha : RecipeHeight g p a) (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    Joint g (LeftTrace hn hp z d R i j p X Y) (leftCost g N P R d a b c) := by
  let H := p.1.2.2
  have h₁ := during_height (A:=p.2.1) hn hp H (i*j) R d
    (place_height P p.1.1 p.1.2.1 H (i*j) j d hx) ha (fun _ _ _ => .inl ⟨_,_,_,rfl⟩)
  have h₂ := during_height (A:=fun _ => p.2.2.1) hn hp H j 1 d
    (place_height P p.1.2.1 z H j 1 d hy) ha (fun _ _ _ => .inr (.inl ⟨_,_,rfl⟩))
  have h₃ := contract_height hp i j (during_output h₁) (during_output h₂)
  have h₄ := during_height (A:=fun _ => Power.turn p.2.2.2) hn hp H i 1 d
    (together_height h₃) ha (fun _ _ _ => .inr (.inr ⟨_,_,rfl⟩))
  exact ((h₁.both h₂).both h₃).both h₄

/-- Opposite orientation, with the sparse book transposed and reversed. -/
def RightTrace (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ) (p : Recipe K N)
    (X : Tab K m w) (Y : Tab K w n) (x : K) :=
  let H := p.1.2.2
  let A := place P p.1.1 z H i 1 d X
  let B := place P p.1.2.1 z H j 1 d (Power.turn Y)
  let W := dense hn hp H i d p.2.2.2 A
  let V := dense hn hp H j d p.2.2.1 B
  (During hn hp H i 1 d (fun _ => p.2.2.2) A x ∨
    During hn hp H j 1 d (fun _ => p.2.2.1) B x) ∨
    During hn hp H (i*j) R d (turnBook hn R p.2.1) (exposed hp i j W V) x

def rightCost (g : Gauge K) (N R d a b c : ℕ) :=
  let t := mapCost g N 1 d a b + mapCost g N 1 d a c + g.loss
  t + mapCost g N R d a t + g.loss

theorem right_height (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ)
    {X : Tab K m w} {Y : Tab K w n}
    (ha : RecipeHeight g p a) (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    Joint g (RightTrace hn hp z d R i j p X Y) (rightCost g N R d a b c) := by
  let H := p.1.2.2
  have h₁ := during_height (A:=fun _ => p.2.2.2) hn hp H i 1 d
    (place_height P p.1.1 z H i 1 d hx) ha (fun _ _ _ => .inr (.inr ⟨_,_,rfl⟩))
  have h₂ := during_height (A:=fun _ => p.2.2.1) hn hp H j 1 d
    (place_height P p.1.2.1 z H j 1 d (turn_height hy)) ha
    (fun _ _ _ => .inr (.inl ⟨_,_,rfl⟩))
  have h₃ := exposed_height hp i j (during_output h₁) (during_output h₂)
  have h₄ := during_height (A:=turnBook hn R p.2.1) hn hp H (i*j) R d h₃ ha
    (fun _ _ _ => .inl ⟨_,_,_,rfl⟩)
  exact (h₁.both h₂).both h₄

theorem calcLeft_height (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ) {Y : Tab K n w}
    (ha : RecipeHeight g p a) (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    Table g (Matrix.of (calcLeft hn hp z d R i j p X Y)) (leftCost g N P R d a b c) := by
  apply (joint_cells _).mp
  apply (left_height hn hp z d R i j ha hx hy).sub
  rintro _ ⟨u,v,rfl⟩
  exact .inr (.output _)

theorem calcRight_height (hn : 0 < N) (hp : 0 < P) (z d R i j : ℕ)
    {X : Tab K m w} {Y : Tab K w n}
    (ha : RecipeHeight g p a) (hx : Table g (Matrix.of X) b) (hy : Table g (Matrix.of Y) c) :
    Table g (Matrix.of (calcRight hn hp z d R i j p X Y)) (rightCost g N R d a b c) := by
  apply (joint_cells _).mp
  apply (right_height hn hp z d R i j ha hx hy).sub
  rintro _ ⟨u,v,rfl⟩
  exact .inr (.output _)

end WLMI.ProductBits
