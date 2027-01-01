import FastLDMI.Arms.Route.Flow
import FastLDMI.Arms.TF.Engine

/-! # Compute viability in reverse order using elementary scalar probes -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}

open Dag Scalar
variable [DecidableEq K]

def quietScan (X : Site V K) (r : V → K) : List V → Measured Bool
  | [] => ⟨true,steps [.read,.jump,.write]⟩
  | i :: l =>
    let q := quietScan X r l
    ⟨decide (r i = r X.pivot * X.normal i) && q.result,
      q.time+steps [.read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,.mul,
        .add,.jump,.read,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem quietScan_eq (X : Site V K) (r : V → K) (l : List V) :
    ((quietScan X r l).result = true ↔ ∀ i ∈ l, r i = r X.pivot * X.normal i) ∧
      (quietScan X r l).time = 3 + 15*l.length := by
  induction l with
  | nil => simp [quietScan,steps]
  | cons i l ih =>
    simp only [quietScan,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2,
      List.forall_mem_cons,List.length_cons,steps,List.length_nil]
    exact ⟨trivial,by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem quietScan_perm (X : Site V K) (r : V → K) {l m : List V} (e : l.Perm m) :
    quietScan X r l = quietScan X r m := by
  have h₁ := quietScan_eq X r l
  have h₂ := quietScan_eq X r m
  have a : (quietScan X r l).result = (quietScan X r m).result := by
    apply Bool.eq_iff_iff.mpr
    rw [h₁.1,h₂.1]
    simp only [e.mem_iff]
  have b : (quietScan X r l).time = (quietScan X r m).time := by
    rw [h₁.2,h₂.2,e.length_eq]
  exact congrArg₂ Measured.mk a b

/-- A finite set is stored by a duplicate-free list. Both returned
values and runtime of the scan are independent of list order. -/
def quiet (X : Site V K) (r : V → K) :=
  Quot.liftOn X.zone.val (quietScan X r) (fun _ _ e => quietScan_perm X r e)

def finds (r : V → K) : List (Site V K) → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | X :: P =>
    let q := finds r P
    let c := quiet X r
    ⟨(!c.result) || q.result,q.time+c.time+steps [.read,.jump,.read,.jump,
      .read,.read,.jump,.read,.jump,.write]⟩

def marks (B : Matrix V V K) (f : V → K) : List (Site V K) → Measured (List (Site V K))
  | [] => ⟨[],steps [.read,.jump,.write]⟩
  | X :: P =>
    let m := marks B f P
    let q := finds (B X.pivot) m.result
    let v := decide (f X.pivot ≠ 0) || q.result
    ⟨if v then X :: m.result else m.result,
      m.time+q.time+steps [.read,.jump,.read,.jump,.read,.read,.read,.jump,.read,
       .read,.read,.jump,.read,.jump,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem quiet_eq (X : Site V K) (r : V → K) :
    ((quiet X r).result = true ↔ X.off r) ∧ (quiet X r).time = 3 + 15*X.zone.card := by
  have m : (X.zone.toList : Multiset V) = X.zone.val := X.zone.coe_toList
  unfold quiet
  rw [← m]
  change ((quietScan X r X.zone.toList).result = true ↔ _) ∧ (quietScan X r X.zone.toList).time = _
  simpa [Site.off] using quietScan_eq X r X.zone.toList

omit [Fintype V] [DecidableEq V] in
theorem finds_eq (r : V → K) (P : List (Site V K)) :
    (finds r P).result = true ↔ ∃ X ∈ P, ¬ X.off r := by
  induction P with
  | nil => simp [finds]
  | cons X P ih =>
    simp only [finds,Bool.or_eq_true,ih]
    have y : (!(quiet X r).result) = true ↔ ¬X.off r := by
      rw [← (quiet_eq X r).1];cases (quiet X r).result <;> simp
    rw [y]
    simp

theorem Flow.detect (z : Flow h B f s P t) (r : V → K) :
    (finds r (marks B f P).result).result = true ↔ hit h B s f r := by
  induction P generalizing s r with
  | nil => simp [marks,finds,z.last]
  | cons X P ih =>
    obtain ⟨u,a,d,k,rfl,c,l⟩ := z.step
    rw [reachable a d k c l.clean,marks,finds_eq]
    have j := ih l (B X.pivot)
    have q := ih l r
    rw [finds_eq] at q
    simp only [Bool.or_eq_true,decide_eq_true_eq,j,← q,Viable]
    split <;> simp_all

end FastLDMI.Arms.Route

/-! # Total cost of the backward pass -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}

open Dag Scalar
variable [DecidableEq K]

theorem Flow.query_bound (z : Flow h B f s P t) (r : V → K) :
    (finds r (marks B f P).result).time ≤ 30*s.card+3 := by
  induction P generalizing s with
  | nil => simp [finds,marks,steps]
  | cons X P ih =>
    obtain ⟨u,a,d,k,rfl,c,l⟩ := z.step
    have m := ih l
    have y := card_pos.mpr (show X.zone.Nonempty from ⟨_,a.mem⟩)
    rw [card_union_of_disjoint c.disjoint,marks]
    split
    · rw [finds]
      simp only [(quiet_eq X r).2,steps,List.length_cons,List.length_nil]
      omega
    exact m.trans (by omega)

theorem Flow.mark_bound (z : Flow h B f s P t) :
    (marks B f P).time ≤ 50*s.card^2+3 := by
  induction P generalizing s with
  | nil => simp [marks,steps]
  | cons X P ih =>
    obtain ⟨u,a,d,k,rfl,c,l⟩ := z.step
    have m := ih l
    have w := l.query_bound (B X.pivot)
    have y := card_pos.mpr (show X.zone.Nonempty from ⟨_,a.mem⟩)
    rw [card_union_of_disjoint c.disjoint,marks]
    simp only [steps,List.length_cons,List.length_nil]
    have h : 50*u.card^2+30*u.card+18 ≤ 50*(X.zone.card+u.card)^2 := by
      nlinarith
    omega

def enabled (B : Matrix V V K) (f : V → K) (X : Site V K)
    (P : List (Site V K)) :=
  decide (f X.pivot ≠ 0) || (finds (B X.pivot) (marks B f P).result).result

theorem Flow.enabled (p : Flow h B f u P t) :
    Route.enabled B f X P = true ↔ Viable h B f X u := by
  rw [Route.enabled,Bool.or_eq_true,p.detect,decide_eq_true_eq]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem marks_cons (B : Matrix V V K) (f : V → K) (X : Site V K)
    (P : List (Site V K)) :
    (marks B f (X :: P)).result = if enabled B f X P then
      X :: (marks B f P).result else (marks B f P).result := rfl

end FastLDMI.Arms.Route

/-! # Choosing the highest successful label in a child -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Route
open Polar TF

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {X Y : Site V K} {P Q L : List (Site V K)} {f r g x y : V → K}

open Dag Scalar
variable [DecidableEq K] {n c u' : ℕ} {F : Book V K n} {E : Engine V K}

def first : List K → Measured ℕ
  | [] => ⟨0,steps [.read,.jump,.write]⟩
  | a :: L =>
    if a = 0 then
      let k := first L
      ⟨k.result+1,k.time+steps [.read,.jump,.read,.jump,.read,.jump,.read,.add,.write]⟩
    else
      ⟨0,steps [.read,.jump,.read,.jump,.write]⟩

theorem first_time (L : List K) : (first L).time ≤ 10*(L.length+1) := by
  induction L with
  | nil => simp [first,steps]
  | cons x L ih =>
    rw [first]
    split <;> simp only [steps,List.length_cons,List.length_nil] <;> omega

theorem first_spec {f : Fin n → K} (z : ¬∀ i, f i = 0) :
    ∃ i : Fin n, (first (List.ofFn f)).result = i.val ∧ (∀ j < i, f j = 0) ∧ f i ≠ 0 := by
  induction n with
  | zero => exact (z (fun i => Fin.elim0 i)).elim
  | succ n ih =>
    rw [List.ofFn_succ,first]
    split
    next h =>
      have m : ¬ ∀ i : Fin n, f i.succ = 0 := by
        intro q
        apply z
        exact Fin.cases h q
      obtain ⟨i,y,b,a⟩ := ih m
      refine ⟨i.succ,by simp [y],?_,a⟩
      refine Fin.cases (fun _ => h) (fun j e => b j ?_)
      exact Fin.succ_lt_succ_iff.mp e
    next h => exact ⟨0,rfl,fun _ e => (Fin.not_lt_zero _ e).elim,h⟩

inductive Choose (E : Engine V K) (r : V → K) : List V → ℕ → Prop
  | fetch {q b} :
      E.fetch (first (E.eval r).result).result q b →
      Choose E r q ((E.eval r).time+(first (E.eval r).result).time+b+
        steps [.read,.jump,.read,.jump,.read,.jump,.write])

theorem first_good (p : F.Rule h B X) (g : Good E F c) (w : ¬X.off r) :
    ∃ i, (first (E.eval r).result).result = i.val ∧ F.starts r i := by
  rw [g.run]
  exact first_spec (fun y => w ((p.iff r).mp y))

theorem choose_exists (p : F.Rule h B X) (g : Good E F c) (w : ¬X.off r) :
    ∃ q t, Choose E r q t := by
  obtain ⟨i,v,_⟩ := first_good p g w
  obtain ⟨q,b,k⟩ := g.exists_fetch i
  exact ⟨q,_,.fetch (b := b) (by rw [v];exact k)⟩

theorem Choose.sound {L : List V} (p : F.Rule h B X) (g : Good E F c)
    (w : ¬X.off r) (z : Choose E r L u') :
    L.Nodup ∧ Maximal h B X r L.toFinset ∧ u' ≤ (2*c+40)*X.zone.card^2 := by
  obtain ⟨i,v,y⟩ := first_good p g w
  cases z with
  | @fetch b u =>
    rw [v] at u
    obtain ⟨z,t,q⟩ := g.fetch_spec i _ _ u
    refine ⟨z,by rw [t];exact p.first _ _ y,?_⟩
    have m := g.time r
    have e := first_time (E.eval r).result
    have l : (E.eval r).result.length = n := by rw [g.run,List.length_ofFn]
    rw [l] at e
    rw [← p.dim]
    simp only [steps,List.length_cons,List.length_nil]
    ring_nf at *
    omega

end FastLDMI.Arms.Route
