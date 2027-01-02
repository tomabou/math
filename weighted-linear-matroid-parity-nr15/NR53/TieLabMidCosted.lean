import NR53.TieLabMidConvert

/-! A table of all physical entries, including those inside each active root. Only the row by width rectangle is materialized. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle
section
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical

section
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {w : Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k l : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}

def board (z : Cabinet F) (v : Grid F) : Data F :=
  ((Repair.printed z).1,(Repair.printed z).2.1,v,(Repair.printed z).2.2.2)

def Reads (a : ℕ) (v : Grid F) (K : Matrix (Fin n) (Fin n) F) :=
  ∀ i j : Fin n, i.val < a → v i.val j.val = K i j

def Rect (z : Cabinet F) (v : Grid F) (K : Matrix (Fin n) (Fin n) F) :=
  Alt K ∧ Graded K (shade n z) Bool.not ∧ Reads (Repair.printed z).1.2 v K

theorem Rect.edge (b : Rect z v K) (i j : Fin n) :
    Front.edge (board z v) i.val j.val = K i j := by
  rw [Front.edge]
  split
  · exact b.2.2 i j (by assumption)
  split
  next m => rw [zero_sub,b.1.entry i j]; exact congrArg Neg.neg (b.2.2 j i m)
  next e d =>
    by_contra g
    have t := b.2.1 i j (Ne.symm g)
    change ¬i.val < (Repair.printed z).1.2 at e
    change ¬j.val < (Repair.printed z).1.2 at d
    simp [shade,side,e,d] at t

theorem graded_off (b : Graded K color Bool.not) : ∀ i j, K i j ≠ 0 → color i ≠ color j := by
  intro i j h e
  have m := b i j h
  rw [← e] at m
  cases y : color i <;> simp [y] at m

/-! The search chooses a guide from masked contacts alone. Apply this guide to all contacts by composing the forward row correction and the recorded undo at expiry. -/
def cell (x : Data F) (r : MapData F) (y : Mid F) (i j : ℕ) : F :=
  let a := y.2
  let pin := y.1.1.1.1.2.1
  Front.bend x r i j + scaleBack a j * Front.bend x r i (pin j) +
    scaleBack a i * (Front.bend x r (pin i) j + scaleBack a j * Front.bend x r (pin i) (pin j))

def sweepTab (z : Cabinet F) (v : Grid F) : Grid F :=
  rectangle (Repair.printed z).1.2 (Repair.printed z).1.1
    (cell (board z v) (contact z) (climb z))

abbrev Atlas (F : Type) := Cabinet F × Grid F

def action (y : Atlas F) : Atlas F :=
  if leftTime y.1 = 0 then y else (hopBack y.1,sweepTab y.1 y.2)

def sweep (y : Atlas F) := action^[leftTime y.1] y

def estimate (y : Atlas F) := ((leftTime y.1:ℝ)+1)*visitTime y.1.1

theorem idle (y : Atlas F) (e : leftTime y.1 = 0) (k : ℕ) : action^[k] y = y :=
  Function.iterate_fixed (show action y = y from ite_eq_left e) k

theorem one (w : Look A z P₀) (v : Grid F) :
    action (z,v) = (hopBack z,sweepTab z v) :=
  ite_eq_right w.positive.ne'

/-! The sweep writes the entire transported rectangular matrix, including entries between distinct groups. -/
theorem cell_value (w : Look A z P₀) (b : Rect z v K) (i j : Fin n) :
    cell (board z v) (contact z) (climb z) i.val j.val =
      transport (TickMatrix w) K i j := by
  rw [TickMatrix,← transport_comp,unfold_contact]
  have q (i j : Fin n) : Front.bend (board z v) (contact z) i.val j.val =
      transport (slide w.guide) K i j := by
    rw [slide_contact]
    exact w.view.pulled b.edge i j
  simp only [cell,w.registered.root.data.hub,w.registered.scale,Wedge.home,q]

theorem step_rect (w : Look A z P₀) (b : Rect z v K) :
    Rect (hopBack z) (sweepTab z v) (transport (TickMatrix w) K) := by
  refine ⟨transport_alt _ b.1,?_,?_⟩
  · have m : Preserves (1 : Matrix (Fin n) (Fin n) F) (shade n z) (shade n z) :=
      internal_id _
    have t := tick_side w m
    rw [Matrix.mul_one] at t
    exact t.cross (graded_off b.2.1)
  intro i j e
  change i.val < (Repair.printed z).1.2 at e
  rw [sweepTab,show (Repair.printed z).1.1 = n from w.state.root.data.length,
    rectangle_in _ e j.isLt,cell_value w b]

/-! Iterating the paired transition for the original time budget produces the same cabinet as the proven one-source walk. Trial columns and the table use the same transitions. -/
theorem same_view (y : Atlas F) :
    visitTime (action y).1.1 = visitTime y.1.1 := by
  rw [action]
  split <;> rfl

theorem same_rate (y : Atlas F) (k : ℕ) :
    visitTime (action^[k] y).1.1 = visitTime y.1.1 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',same_view,ih]

theorem sweep_fst (j : Walk A z P₀ z') (h : leftTime z ≤ T) (v : Grid F) :
    (action^[T] (z,v)).1 = z' := by
  induction j generalizing v T with
  | stop _ e => rw [idle (_,v) e]
  | @step U H _ B A z y P₀ w _ ih =>
    have a := w.pos
    have u := w.le
    cases T with
    | zero => omega
    | succ t =>
      rw [Function.iterate_succ_apply,one w]
      exact ih (by rw [Look.spent];omega) _

/-! One and the same product of event matrices gives the received prices, external matrix, all future signals, and the hidden forest in a simultaneous sweep. -/
set_option maxHeartbeats 900000 in
theorem journey (j : Walk A z P₀ z') (r : Frame d P α K x A z u D)
    (h : Separated d P K) (m : Timed d P α x)
    (a : Uncut J root (piles n z) (Wedge.home A) B.B (transport D K) M)
    (e : Pulls D M W) (b : Preserves D color (shade n z)) (g : Internal q D)
    (c : Partitioned q A) (k : Rect z v (transport D C)) (l : leftTime z ≤ T) :
    ∃ G N, Passage d P α K x (u+leftTime z) (evalAt n z'.1.1.1.2) G ∧
      Above (evalAt n z'.1.1.1.2) (G *ᵥ x) (α+(u+leftTime z)) ∧
      Pulls G N W ∧ Preserves G color (shade n z') ∧ Internal q G ∧
      Reached J root z' (transport G K) (G *ᵥ x) N ∧
      Rect z' (action^[T] (z,v)).2 (transport G C) ∧ Tracks z z' D G := by
  induction j generalizing u D M T v with
  | stop y i =>
    rw [i,Nat.cast_zero,add_zero,idle (_,v) i]
    exact ⟨D,M,r.route,r.above y,e,b,g,⟨_,_,inferInstance,inferInstance,_,_,_,y,r.source,a⟩,k,
      fun _ _ _ => id⟩
  | @step U H _ B A z y P₀ w _ ih =>
    have t := w.le
    have p := w.pos
    cases T with
    | zero => omega
    | succ T =>
      obtain ⟨L,a',e'⟩ := event w a
      have k' := step_rect w k
      rw [transport_comp] at a' k'
      have eq : u+(elapsed z:ℤ)+leftTime (hopBack z) = u+leftTime z := by
        rw [Look.spent];omega
      obtain ⟨G,N,y₀,y₁,y₂,y₃,y₄,y₅,y₆,y₇⟩ := ih (r.step h m w) a' (e'.comp e)
        (tick_side w b) ((c.tick w).comp g) (c.step w) k' (by rw [Look.spent];omega : leftTime _ ≤ T)
      rw [← eq,Function.iterate_succ_apply,one w]
      refine ⟨G,N,y₀,y₁,y₂,y₃,y₄,y₅,y₆,?_⟩
      intro i r v z₀
      apply y₇ i r v
      rw [tick_trial w i r,z₀,mulVec_mulVec]

end

/-! Initial sweep conditions in shifted prices. The computation itself need not read any release time. -/
section
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k l : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}

structure Prepared (q : Fin n → Y) (d : Fin n → ℤ) (z : Cabinet F) (v : Grid F)
    (A : Hubs B H) (P₀ : H → FamilyOut F (Fin n))
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (root : Fin n → Fin n) : Prop where
  matrix : Rect z v K
  ready : Stacked A z P₀
  area : Groups q A
  grouped : ∀ i j, q i = q j → d i = d j
  start : z.1.1.2.1 = 0
  early : ∀ i, 0 ≤ d i
  late : ∀ i, d i ≤ leftTime z
  signal : Timed d (evalAt n z.1.1.1.2) 0 B.c
  table : B.B = Repair.mask A (onChildren q K)
  uncut : Uncut (Uncut.change (onChildren q K) M) root (piles n z) (Wedge.home A) B.B
    (onChildren q K) M
  valid : ∀ i, TrueDepth (piles n z i)

namespace Prepared
variable (w : Prepared q d z v A P₀ K M root)
include w

theorem partition : Partitioned q A := by
  refine ⟨w.area,?_⟩
  rw [w.table]
  exact fun _ _ t => onChildren_local _ _ _ _ (mask_support t).2

theorem apart : Separated d (evalAt n z.1.1.1.2) (onChildren q K) :=
  fun i j e t => (e (w.grouped i j (onChildren_local _ _ i j t))).elim

theorem frame : Frame d (evalAt n z.1.1.1.2) 0 (onChildren q K) B.c A z 0 1 := by
  refine ⟨.zero (internal_id _) Carries.ident isUnit_one,
    fun i j e _ => w.grouped _ _ (w.area i j e),?_,by simp,by simp [w.start]⟩
  intro i j t _
  rw [w.table,Repair.mask,Matrix.of_apply,ite_eq_right (fun e => t (w.grouped _ _ (w.area i j e)))]
  simp [transport]

end Prepared

end

/-! Interface exported after a sweep, retaining the full exterior table and every trial column. -/
section
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {w : Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k l : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
  {X : Type} {τ : Reprice.Task X n}
variable {a R T : ℕ} {v v' : Grid F}

def Listed (q : Fin n → Y) (root : Fin n → Fin n) (z : Cabinet F)
    (K : Matrix (Fin n) (Fin n) F) (M : (Fin n → F) →ₗ[F] (Fin n → F)) :=
  ∃ (U H : Type) (_ : Fintype U) (_ : Fintype H) (B : Family F (Fin n) U) (A : Hubs B H),
    Panel A root (Front.paint n z.1.1) (evalAt n z.1.1.1.2) (piles n z) K M ∧
    currentPin n z = Wedge.home A ∧ Groups q A

structure Returned (τ : Reprice.Task X n) (q : Fin n → Y) (d : Fin n → ℤ)
    (z z' : Cabinet F) (v' : Grid F) (x : Fin n → F)
    (K G : Matrix (Fin n) (Fin n) F)
    (M N : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  tape : (Repair.printed z').1 = (Repair.printed z).1
  trials : z'.1.2.1 = z.1.2.1
  unit : IsUnit G
  localG : Internal q G
  sides : Preserves G (shade n z) (shade n z')
  link : Pulls G N M
  result : Rect z' v' (transport G K)
  tracks : Tracks z z' 1 G
  archive : Listed q (Recording.label τ) z' (transport G K) N
  active : Delayed d (evalAt n z.1.1.1.2) (leftTime z) (evalAt n z'.1.1.1.2) G
  source : Above (evalAt n z'.1.1.1.2) (G *ᵥ x) (leftTime z)
  same : ∀ k, leafPrice n z' (τ.fst k) + leafPrice n z' (τ.snd k) =
    leafPrice n z (τ.fst k) + leafPrice n z (τ.snd k)
  time : ∀ i : Fin n, Spent i z z' ((leftTime z:ℤ)-d i)

/-! The full unmasked table agrees with the reached cabinet on every final group. It can therefore serve as input for a coarser level. -/
theorem list_full (g : Internal q G) (v : Alt K) (t : StableGroups q z')
    (u : ∀ i, TrueDepth (piles n z' i))
    (h : Reached J root z' (transport G (onChildren q K)) x N) :
    Listed q root z' (transport G K) N := by
  obtain ⟨_,_,_,_,_,A,_,a,_,b⟩ := h
  have r := Panel.ready a b (transport_alt G (onChildren_alt q v)) u
  have m := (stable_groups a).mp t
  have k : AgreesOn q (onChildren q K) K := fun _ _ t => onChildren_same t
  exact ⟨_,_,inferInstance,inferInstance,_,A,r.retable m (k.transport g) (transport_alt G v),
    (Phys.printed a.root.data).1,m⟩

theorem Prepared.spent (w : Prepared q d z v A P₀ K M root) (j : Walk A z P₀ z')
    (i : Fin n) : Spent i z z' ((leftTime z:ℤ)-d i) := by
  have t := spent_walk j w.frame w.apart w.signal i
  have u := w.early i
  have m := w.late i
  unfold Spent at *
  omega

/-! A parallel sweep from one prepared board is sound for all disjoint groups and charges at most the released amount to each individual leaf. -/
set_option maxHeartbeats 1150000 in
theorem Prepared.run [Fintype H] (w : Prepared q d z v A P₀ K M (Recording.label τ)) :
    ∃ G N, Returned τ q d z (sweep (z,v)).1 (sweep (z,v)).2 B.c K G M N := by
  have j := Front.walk w.ready
  have e : (sweep (z,v)).1 = conclude z := sweep_fst j le_rfl v
  rw [e]
  have k := w.uncut
  have l : transport (1 : Matrix (Fin n) (Fin n) F) (onChildren q K) = onChildren q K :=
    by simp [transport]
  have r : Rect z v (transport 1 K) := by simpa [transport] using w.matrix
  obtain ⟨G,N,c,y,g,m,u,o,b,t⟩ := journey j w.frame w.apart w.signal (by rw [l];exact k)
    (Pulls.ident M) (show Preserves (1 : Matrix (Fin n) (Fin n) F) (shade n z) (shade n z)
      from internal_id _) (internal_id q) w.partition r le_rfl
  rw [zero_add] at c y
  rw [zero_add] at y
  obtain ⟨lat,unit⟩ := c.control w.apart w.signal
  exact ⟨G,N,j.finished.2.2,j.finished.2.1,unit,u,m,g,b,t,
    list_full u w.matrix.1 (w.partition.after j) (walk_depth j w.valid) o,
    lat,y,pair_cost j k w.valid,w.spent j⟩

end

end

/-! Each corrected full-table cell uses at most four forward evaluations and two recovery coefficients. -/
section
open Front
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
  {z : X → Cabinet F} {v : X → Grid F} {x : X → Data F} {r : X → MapData F}
  {y : X → Mid F} {a : X → Atlas F} {i j : X → ℕ}

theorem fixed_board (g : Fixed F z) (u : Fixed F v) :
    Fixed F (fun i => board (z i) (v i)) := by
  have l := g.fst.fst.fst.fst
  exact l.fst.pair (l.snd.fst.pair (u.pair l.snd.snd.snd))

theorem fixed_cell (b : Fixed F x) (h : Fixed F r) (m : Fixed F y)
    (u : Fixed F i) (w : Fixed F j) :
    Fixed F (fun k => cell (x k) (r k) (y k) (i k) (j k)) := by
  have l := m.fst.fst.fst.fst.snd.fst
  exact ((bend_cost b h u w).add ((scaleBack_cost m.snd w).mul (bend_cost b h u (l.get w)))).add
    ((scaleBack_cost m.snd u).mul ((bend_cost b h (l.get u) w).add ((scaleBack_cost m.snd w).mul (bend_cost b h (l.get u) (l.get w)))))

/-! The rectangular update is paid using the same aspect bound as the underlying visit. -/
abbrev Visible (F : Type) := Data F × MapData F × Mid F

theorem paid_table (y : I → Atlas F) :
    Paid F y (fun i => sweepTab (y i).1 (y i).2) (fun i => visitTime (y i).1.1) := by
  have a : Budget (fun i => visitTime (y i).1.1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have u := Fixed.var (F:=F) (X:=Atlas F)
  have t := (fixed_board u.fst u.snd).paid y a
  have b : Paid F y (fun i => (y i).1) (fun i => visitTime (y i).1.1) := Paid.input.fst
  have c := (paid_arm (fun i => (y i).1)).seq
    ((travel_cost _).mono (fun i => smaller (y i).1.1))
  have v := t.pair ((b.seq c.fst).pair (b.seq (paid_climb _)))
  have g := Fixed.var (F:=F) (X:=Visible F)
  have w := Fixed.var (F:=F) (X:=(Visible F × ℕ) × ℕ)
  have h := w.fst.fst
  have r := fixed_cell h.fst h.snd.fst h.snd.snd w.fst.snd w.snd
  refine v.seq (g.fst.fst.snd.payRect g.fst.fst.fst r _ a ?_)
  intro i
  obtain ⟨l,s,p⟩ := aspect_box (Repair.printed (y i).1)
  exact ⟨l.trans (smaller _),s.trans (smaller _),p.trans (smaller _)⟩

/-! The charged paired transition includes the unmasked table and the entire ordinary tick. -/
theorem paid_action (y : I → Atlas F) :
    Paid F y (fun i => action (y i)) (fun i => visitTime (y i).1.1) := by
  have a : Budget (fun i => visitTime (y i).1.1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have b : Paid F y (fun i => (y i).1) (fun i => visitTime (y i).1.1) := Paid.input.fst
  have p := b.seq ((paid_climb _).seq (paid_restoreAll _))
  have u := Fixed.var (F:=F) (X:=Atlas F × Atlas F)
  exact (Paid.input.pair (p.pair (paid_table y))).thenFixed (.by_test
    (u.fst.fst.fst.fst.snd.snd.fst.eq (.num 0)) u.fst u.snd) a

/-! Price the actual sweep, including all iterations after early completion, by the initial time budget times the rectangular visit cost. -/
theorem estimate_pos (y : Atlas F) : 1 ≤ estimate y :=
  one_le_mul_of_one_le_of_one_le (by simp)
    ((aspect_bound _).trans (smaller _))

set_option maxHeartbeats 1800000 in
theorem paid_sweep (y : I → Atlas F) :
    Paid F y (fun i => sweep (y i)) (fun i => estimate (y i)) := by
  have u : Budget (fun i => visitTime (y i).1.1) :=
    fun i => (aspect_bound _).trans (smaller _)
  have h : Budget (fun i => estimate (y i)) := fun _ => estimate_pos _
  have c : Paid F y (fun i => leftTime (y i).1) (fun i => estimate (y i)) :=
    Paid.input.fst.fst.fst.snd.snd.fst
  let s := fun i k => action^[k] (y i)
  unfold sweep
  refine Paid.loop (s:=s) (n:=fun i => leftTime (y i).1) (a:=y) h u 1 ?_ c Paid.input ?_
  · intro i
    rw [estimate,Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans (u i))
  let j := fun t : Tick (fun i => leftTime (y i).1) => s t.1 t.2.val
  have p := (paid_action j).mono (U:=fun t => visitTime (y t.1).1.1)
    (fun t => (same_rate (y t.1) t.2.val).le)
  have e : Paid F j (fun t => s t.1 (t.2.val+1)) (fun t => visitTime (y t.1).1.1) := by
    apply p.congr
    intro t
    exact (Function.iterate_succ_apply' action t.2.val (y t.1)).symm
  exact Paid.input.snd.seq e

end

end NR53.Repair.Actual.Middle
