import NR53.ReserveOfficeCost
import NR53.ReserveAscent
import NR53.SteerCost

/-! The cost of one publication is proportional to the actual adjacency length plus two times the union-depth bound. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ}
open Front
variable {f₁ : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}
variable {B : I → Data F} {R : I → Dir} {K J N P : I → ℕ} {D : I → Ids}
  {Y : I → Stick F} {O : I → Log F} {Q : I → Index}
variable {Z : I → Office F} {z₁ : X → Office F} {A : I → Reply}

theorem paid_neighbors (z : Paid F x Z T) (q : Paid F x Q T)
    (y : Paid F x Y T) (a : Paid F x N T) (t₀ : Budget T)
    (e : ∀ i, (degree (Q i) (N i+1):ℝ) ≤ T i) :
    Paid F x (fun i => neighbors (Z i).1.1 (Q i) (Y i) (N i)) T := by
  have w := Fixed.var (F:=F) (X:=Request F)
  have v := (z.fst.fst.pair (q.pair (y.pair a))).seq
    (paid_ask w.fst w.snd.fst w.snd.snd.fst w.snd.snd.snd t₀ e)
  exact (a.pair v.snd).thenFixed ((Fixed.left.inc (.num 1)).pushId Fixed.right) t₀

def actionFee (q : Index) (k i : ℕ) := (degree q (i+1)+2)*k

/-! The loop bound is public. Only the parent links actually followed are charged. No adjacency query occurs in the loop. -/
def depth (a : Climber F) : ℝ := (a.2.1:ℝ)+1

theorem depth_one : Budget (depth (F:=F)) := fun _ => by simp [depth]

theorem check_cost : Paid F id (check (F:=F)) depth := by
  have b := depth_one (F:=F)
  have h := Paid.input (a:=@id (Climber F)) (F:=F) (T:=depth)
  have y := paid_card h.fst h.snd.fst h.snd.snd.fst b (fun _ => by simp [depth])
  exact (h.snd.snd.snd.pair y.snd.fst).thenFixed (fixed_press Fixed.left Fixed.right) b

theorem lift_cost : Paid F id (liftOne (F:=F)) depth := by
  have h := Paid.input (a:=@id (Climber F)) (F:=F) (T:=depth)
  exact (paid_climb h.fst h.snd.fst h.snd.snd.fst depth_one
    (fun _ => by simp [depth])).pair h.snd

/-! One and the same program scans uncorrected contacts once, follows precisely the required links, forms the corrected direction, and updates all affected groups. -/
theorem paid_launch (z : Paid F x Z T) (q : Paid F x Q T)
    (u : Paid F x K T) (a : Paid F x N T) (t₀ : Budget T)
    (e : ∀ i, (degree (Q i) (N i+1):ℝ) ≤ T i) :
    Paid F x (fun i => launch (Z i) (Q i) (K i) (N i)) T := by
  have w := Fixed.var (F:=F) (X:=Pane F × Index × ℕ)
  have v := (z.fst.fst.pair (q.pair a)).seq
    (paid_ask w.fst w.snd.fst (fixed_unit w.snd.snd) w.snd.snd t₀ e)
  exact z.pair (u.pair (a.pair v))

/-! Read the old velocity using the original number. Exactly the new candidates make a full registration, before the first raw test. -/
abbrev Config (F : Type) := MapData F × ℕ × ℕ × ℕ
abbrev Station (F : Type) := Office F × Index

def oldAt (b : MapData F) (i : ℕ) : Bool :=
  decide (rateAt b i ≤ -1) && decide (-1 ≤ rateAt b i)

theorem oldAt_iff {b : MapData F} : oldAt b i = true ↔ rateAt b i = -1 := by
  simp only [oldAt,Bool.and_eq_true,decide_eq_true_eq]
  exact le_antisymm_iff.symm

def allowEntry (c : Config F) (q : Index) (i : ℕ) :=
  if oldAt c.1 i then q else fan c.2.1 c.2.2.1 i q

def amount (c : Config F) (i : ℕ) :=
  if oldAt c.1 i then 0 else count c.2.1 c.2.2.1 i

def Submit (c : Config F) (s : Station F) (i : ℕ) (s' : Station F) (t : ℕ) :=
  s'.2 = allowEntry c s.2 i ∧ DoneAt s'.2 c.2.2.2 i s.1 s'.1 t

def receipt (c : Config F) (s' : Station F) (i t : ℕ) :=
  amount c i + feeAt s'.2 c.2.2.2 i t

theorem admit_more (c : Config F) (q : Index) (i : ℕ) :
    More q (allowEntry c q i) (2*amount c i) := by
  unfold allowEntry amount
  split
  · rw [mul_zero];exact More.refl _
  · exact fan_more ..

theorem fixed_oldAt {b : X → MapData F} (v : Fixed F b) (u : Fixed F i₁) :
    Fixed F (fun i => oldAt (b i) (i₁ i)) := by
  have a := rate_cost v u
  exact (a.le (.int (-1))).both ((Fixed.int (-1)).le a)

end NR53.Reserve
