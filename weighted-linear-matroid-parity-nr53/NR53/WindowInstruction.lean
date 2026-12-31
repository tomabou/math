import NR53.WindowTrial
import NR53.UncutThinSend
import NR53.BranchedMeasure
import NR53.QueryQuote

/-! Materialization of the owner indicators, updated price vector and cut using scalar loops only. The column array is handled by the numerical program. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool} {b : Mem ℕ}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
namespace Window
open Front.Look Phys.Uncut

section
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph

section
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}

theorem room_work (x : Job F) :
    (x.1.1.1:ℝ) ≤ work x ∧ (axes x.2:ℝ) ≤ work x ∧
    (x.1.1.1:ℝ)*axes x.2 ≤ work x := by
  have a : ((axes x.2:ℝ)+1)*((x.1.1.1:ℝ)+1) ≤ work x :=
    (le_add_of_nonneg_left (zero_le_one.trans (aspect_bound _))).trans (box (plain x)).1
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

def probeData (x : Job F) (M : ℕ) :=
  (thin (Events.trial x M),(Events.trial x M).1.2,4*M)

set_option maxHeartbeats 800000 in
theorem paid_data (X : I → Job F) (M₁ : I → ℕ) :
    Paid F (fun i => (parts (X i),M₁ i)) (fun i => probeData (X i) (M₁ i))
      (fun i => work (X i)) := by
  let Y := fun i => parts (X i)
  let S := fun i => supply (Y i) (M₁ i)
  let a := fun i => (S i,(X i).1.1.1,M₁ i)
  have b := (readyWork X).budget
  have o := paid_supply Y M₁
  have c := o.pair (Paid.input.fst.fst.fst.fst.pair Paid.input.snd)
  let B := Depot F × ℕ × ℕ
  have v := Fixed.var (F:=F) (X:=B)
  have g := Fixed.var (F:=F) (X:=(B × ℕ) × ℕ)
  have y := g.fst.fst
  have z := y.fst.fst.fst.fst.snd.fst.get (y.fst.fst.snd.get g.fst.snd)
  have q := v.snd.fst.payRect v.fst.fst.fst.fst.fst.fst
    (Fixed.by_test (z.eq g.snd) (.lit 1) (.lit 0)) a b (fun i => room_work (X i))
  have l := (Fixed.num 4).times v.snd.snd
  have n := l.inc (Fixed.num 2)
  have d := v.fst.fst.fst.pair ((Fixed.int 0).pair (n.pair n.empty))
  have u := (v.snd.fst.paid a b).pair q
  have w := ((d.paid a b).pair u).thenFixed thin_packet b
  exact c.seq ((w.pair (v.fst.snd.paid a b)).pair (u.pair (l.paid a b)))

end

/-! The high-level probe now has the very same table of displacements as the scalar path, including entries outside the selected sites. -/
section
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
variable (e : ∀ i, Setup (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
  (u : ∀ i, Preferred (X i).2 (V i).2 (4*M₁ i+2))

include e u

set_option maxHeartbeats 800000 in
theorem paid_reports (d : 0 < δ) :
    Paid F (fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
      (fun i => reports (X i) (M₁ i))
      (fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)) := by
  let a := fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)
  let t := fun i => work (X i)
  have x := Paid.input (a:=a) (F:=F) (T:=t)
  have y := x.fst.seq (paid_data X M₁)
  have n := x.fst.fst.snd.fst.fst.fst.fst.fst
  have k := x.snd.fst.pair (n.pair x.snd.snd.fst)
  have l := (k.pair (y.fst.pair x.snd.snd.snd)).pair y.snd
  have w := Extra.paid_verdict (K₅:=K₁) (N₅:=N₁) (s₅:=s₁) d
    (fun i => (e i).trial (u i)) (fun i => (e i).fit) (fun i => (e i).room)
    (fun i => 4*M₁ i)
  exact (l.mono (fun i => work_le δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))).seq
    (w.mono (fun i => le_add_of_nonneg_left ((readyWork X).budget.nonneg i)))

theorem paid_measure (d : 0 < δ) :
    Paid F (fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
      (fun i => measure (X i) (M₁ i))
      (fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)) := by
  have h := fun i => work_le δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)
  have q := readyWork X
  have y := Paid.input (F:=F) (a:=fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
    (T:=fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i))
  have c := (y.fst.seq ((paid_capPlan (fun i => parts (X i)) M₁).mono h)).pair (paid_reports e u d)
  have l := paid_table (F:=F) (x:=fun i => (X i).1) (y:=fun i => planTo (X i).1 (M₁ i))
    (s:=fun i => reports (X i) (M₁ i)) q (fun i => by unfold spanTree;omega)
    (fun i => plan_small _ _)
  exact (y.fst.fst.fst.pair c).seq (l.mono h)

end

end

/-! Each width in the doubling and bisection searches is measured on the same initial dictionary and rectangle. The search program sees neither the optimum width nor any successful trial trace. -/
section
variable {v : RankedGrid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
open Events (answer horizon)
variable {d₁ : ℕ}

abbrev Session (F : Type) := Job F × (ℕ × ℕ) × ℕ × RankedGrid F
def session (x : Job F) (v : RankedGrid F) (K N s : ℕ) : Session F :=
  (parts x,(K,N),s,v)

def cost (δ : ℝ) (x : Job F) (K N s : ℕ) :=
  Doubling.queryCost (fee δ x K N s) (attempt x) (extent x)

theorem one (δ : ℝ) (x : Job F) (K N s M : ℕ) : 1 ≤ fee δ x K N s M :=
  ((readyWork id).budget x).trans (work_le _ _ _ _ _ _)

theorem price_positive (δ : ℝ) (x : Job F) (K N s : ℕ) : 1 ≤ cost δ x K N s :=
  ((one δ x K N s 1).trans (Doubling.start_bound (one _ _ _ _ _) _)).trans
    (Doubling.both_le (one _ _ _ _ _) _ _).1

theorem query (X : I → Job F) (V : I → RankedGrid F) (K₁ N₁ s₁ M₁ : I → ℕ) :
    Paid F (fun i => (session (X i) (V i) (K₁ i) (N₁ i) (s₁ i),M₁ i))
      (fun i => ticket (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)) T :=
  (Paid.input.fst.fst.pair Paid.input.snd).pair Paid.input.fst.snd

variable (e : ∀ i, Setup (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
include e

theorem paid_attempt (d : 0 < δ) (u : ∀ i, Preferred (X i).2 (V i).2 (4*M₁ i+2)) :
    Paid F (fun i => (session (X i) (V i) (K₁ i) (N₁ i) (s₁ i),M₁ i))
      (fun i => attempt (X i) (M₁ i))
      (fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)) := by
  have h := fun i => work_le δ (X i) (K₁ i) (N₁ i) (s₁ i) (M₁ i)
  have q := readyWork X
  have t := (Paid.input.fst.seq ((paid_capPlan (fun i => parts (X i)) M₁).mono h)).pair
    (paid_measure e u d)
  exact (query X V K₁ N₁ s₁ M₁).seq (t.seq
    (Branched.paid_test (y:=fun i => planTo (X i).1 (M₁ i)) (q.budget.grow h)
      (fun i => (q.line i (plan_small _ _).le).trans (h i))))

variable (u : ∀ i M, Preferred (X i).2 (V i).2 (4*M+2)) (bound : ∀ i, Bounded (X i))
include u bound

theorem paid_width (d : 0 < δ) :
    Paid F (fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i)) (fun i => extent (X i))
      (fun i => cost δ (X i) (K₁ i) (N₁ i) (s₁ i)) :=
  Doubling.variable_paid (p:=fun i => attempt (X i)) (T:=fun i => fee δ (X i) (K₁ i) (N₁ i) (s₁ i))
    (fun i => (bound i).iff) (fun _ => one _ _ _ _ _)
    (paid_attempt (X:=fun j : I × ℕ => X j.1) (M₁:=Prod.snd)
      (V:=fun j => V j.1) (K₁:=fun j => K₁ j.1) (N₁:=fun j => N₁ j.1) (s₁:=fun j => s₁ j.1)
      (fun j => e j.1) d (fun j => u j.1 j.2))
    (fun i => (bound i).pos) (fun i => (bound i).upper)
    (Paid.input.fst.seq ((Events.paid_horizon (fun i => parts (X i))).mono
      (fun _ => work_le _ _ _ _ _ _)))

omit e u bound in
def total (δ : ℝ) (x : Job F) (K N s : ℕ) :=
  cost δ x K N s + fee δ x K N s (extent x)

theorem paid_answer (d : 0 < δ) :
    Paid F (fun i => session (X i) (V i) (K₁ i) (N₁ i) (s₁ i)) (fun i => answer (X i))
      (fun i => total δ (X i) (K₁ i) (N₁ i) (s₁ i)) := by
  let a := fun i => extent (X i)
  have q := (paid_width e u bound d).mono
    (U:=fun i => total δ (X i) (K₁ i) (N₁ i) (s₁ i))
    (fun i => le_add_of_nonneg_right (zero_le_one.trans (one _ _ _ _ _ _)))
  have y := paid_measure e (M₁:=a) (fun i => u i _) d
  have m := (query X V K₁ N₁ s₁ a).seq y
  exact (Paid.input.pair q).seq (Paid.input.snd.pair
    (m.mono (fun i => le_add_of_nonneg_left (zero_le_one.trans (price_positive _ _ _ _ _)))))

end

/-! Use only the maximum width ever visited to bound the complete doubled and bisected search. There is no log of a price horizon in this estimate. -/
section
variable {v : Grid F} {δ : ℝ} {K₀ N₀ s₀ t : ℕ}
open Forest Phase Locations Graph

section
variable {I : Type*} {X : I → Job F} {V : I → RankedGrid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
open Events (answer horizon)
variable {d₁ : ℕ}

theorem mono_time (d : ℝ) (K N s : ℕ) {t t' : ℕ} (e : t ≤ t') :
    moveTime d K N s t ≤ moveTime d K N s t' := moveTime_mono _ _ _ _ e

theorem mono_fee (d : ℝ) (x : Job F) (K N s : ℕ) {t t' : ℕ} (e : t ≤ t') :
    fee d x K N s t ≤ fee d x K N s t' :=
  add_le_add le_rfl (mono_time d K N s (by omega))

def ceiling (δ : ℝ) (x : Job F) (K N s : ℕ) :=
  8*(logFactor (extent x):ℝ)*fee δ x K N s (2*extent x)

theorem bounded (d : ℝ) (K N s : ℕ) (b : Bounded x) :
    total d x K N s ≤ ceiling d x K N s := by
  have t : 0 ≤ fee d x K N s (2*extent x) := zero_le_one.trans (one _ _ _ _ _ _)
  have q : cost d x K N s ≤ 7*logFactor (extent x)*fee d x K N s (2*extent x) :=
    Doubling.query_le b.pos t (fun _ h => mono_fee _ _ _ _ _ (h.trans (Doubling.ceiling_le b.pos)))
  have l : 1 ≤ (logFactor (extent x):ℝ) := Nat.one_le_cast.mpr (logFactor_pos _)
  refine (add_le_add q (mono_fee d x K N s (show extent x ≤ 2*extent x by omega))).trans ?_
  unfold ceiling
  linarith only [le_mul_of_one_le_left t l]

end

/-! Compute the modified auxiliary tree and price arrays from the measured answer without another probe. -/
section
variable {I : Type*} {X : I → Job F} {V : I → Grid F} {T : I → ℝ}
  {K₁ N₁ s₁ M₁ : I → ℕ} {x : Job F}
open Events (answer horizon)
variable {d₁ : ℕ}

def instruction (x : Job F) := (tree x,control (prepare x),extent x)

theorem paid_plan (z : I → Job F) :
    Paid F (fun i => (parts (z i),answer (z i))) (fun i => order (z i)) (fun i => work (z i)) := by
  let M := fun i => extent (z i)
  let x := fun i => (parts (z i),answer (z i))
  let T := fun i => work (z i)
  have q := readyWork z
  have w := Paid.input (F:=F) (a:=x) (T:=T)
  have p := (w.fst.pair w.snd.fst).seq (paid_capPlan (fun i => parts (z i)) M)
  have s := w.snd.snd
  have t := w.fst.fst.snd.snd.fst
  have u := paid_shift (F:=F) (m:=fun i => (z i).1.1.1) (t:=fun i => (z i).1.2.2.1)
    (g:=fun i => (planTo (z i).1 (M i)).2.1)
    (u:=fun i => measure (z i) (M i)) q (fun i => by unfold spanTree;omega)
      (fun i => plan_small _ _) (fun i => by unfold spanTree;omega)
  have v := (w.fst.fst.fst.fst.pair (t.pair (p.snd.fst.pair s))).seq u
  exact (p.fst.pair (p.snd.fst.pair (p.snd.snd.fst.pair (s.pair v))))

theorem paid_instruction (z : I → Job F) :
    Paid F (fun i => (parts (z i),answer (z i))) (fun i => instruction (z i)) (fun i => work (z i)) := by
  let x := fun i => (parts (z i),order (z i))
  have u := Paid.input (F:=F) (a:=x) (T:=fun i => work (z i))
  have c := readyWork z
  have f := paid_feeds (F:=F) (r:=fun i => (z i).1) (y:=fun i => order (z i))
    (x:=fun i => (parts (z i)).2.1.1) (d:=fun i => (z i).2.1.2) c.budget
      (fun i => c.line i (by unfold spanTree;omega)) (fun i => (box (plain (z i))).2.2)
  have t := ((u.fst.fst.pair u.snd).pair u.fst.snd.fst).seq f
  have p := (t.fst.pair t.snd.fst).pair u.fst.snd.snd
  exact (Paid.input.fst.pair (paid_plan z)).seq
    (u.snd.snd.snd.snd.snd.pair (p.pair u.snd.fst.fst))

theorem fixed_control : Fixed F (fun w : Depot F × ℕ => (thinPacket (start w.1 w.2).1,w.1.2)) :=
  (fixed_start.fst.seq thin_packet).pair Fixed.var.fst.snd

end

end

end Window

end NR53.Branched
