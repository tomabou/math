import NR53.BundleIntakeProgramme
import NR53.BundleBriefFinal

/-! List both endpoints of every initial alarm and read each additional neighbor once. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {ZZ : I → Pause F} {A₂ : I → Sides} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}
variable {Z : I → Mem Bool} {A₁ : I → Inbox} {c₀ : X → Reserve.Config F}
variable {v₀ : X → Badge} {r₀ : X → Mem ℕ} {e₀ : X → Reserve.Event} {b₂ : X → Mem Bool}
  {h₀ : X → Inbox} {y₂ : X → ℕ} {b₃ : X → Data F} {m₂ : X → Splice.Settings F}
open Finset
variable {q₂ : Index} {u₂ : ℕ → ℕ × ℕ}

def roots (m : ℕ) (d : Alarm.Record) :=
  scan blank (fun i s => enter (enter s (Reserve.first m (Alarm.row (d.2 i))-1))
    (Alarm.col (d.2 i))) d.1

theorem roots_spec (m : ℕ) (d : Alarm.Record) :
    Exact (roots m d) ∧ (roots m d).1.1 ≤ 2*d.1 ∧
      ∀ k < d.1, hit (roots m d) (Reserve.first m (Alarm.row (d.2 k))-1) ∧
        hit (roots m d) (Alarm.col (d.2 k)) := by
  rcases d with ⟨l,f⟩
  induction l with
  | zero => exact ⟨blank_exact,le_rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ l ih =>
    let s := roots m (l,f)
    let a := Reserve.first m (Alarm.row (f l))-1
    let b := Alarm.col (f l)
    have y : Exact s := ih.1
    have p : s.1.1 ≤ 2*l := ih.2.1
    change Exact (enter (enter s a) b) ∧ (enter (enter s a) b).1.1 ≤ 2*(l+1) ∧ _
    refine ⟨(y.enter a).enter b,?_,?_⟩
    · have := (enter_len s a).2
      have := (enter_len (enter s a) b).2
      omega
    intro k hk
    change hit (enter (enter s a) b) (Reserve.first m (Alarm.row (f k))-1) ∧
      hit (enter (enter s a) b) (Alarm.col (f k))
    simp only [(y.enter a).enter_hit,y.enter_hit]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with v|rfl
    · exact ⟨.inl (.inl (ih.2.2 _ v).1),.inl (.inl (ih.2.2 _ v).2)⟩
    · exact ⟨.inl (.inr rfl),.inr rfl⟩

theorem roots_hit {d : Alarm.Record} (l : 0 < degree (seed m d) (i+1)) : hit (roots m d) i := by
  rcases spread_support l with e|⟨k,h,e|e⟩
  · exact absurd e (Nat.not_lt_zero _)
  · have v := (roots_spec m d).2.2 k h
    have a := v.1
    change Reserve.first m (Alarm.row (d.2 k)) = i+1 at e
    rw [e] at a
    exact a
  · change Alarm.col (d.2 k) + 1 = i+1 at e
    rw [← Nat.succ.inj e]
    exact ((roots_spec m d).2.2 k h).2

def touch (s : Shelf) (d : Ids) :=
  NR53.Tape.fold (fun v i => enter v (i-1)) s d

theorem touch_spec (e : Exact u₀') (d : Ids) :
    Exact (touch u₀' d) ∧ (touch u₀' d).1.1 ≤ u₀'.1.1+d.1 ∧
      ∀ i, hit u₀' i ∨ occurs d (i+1) → hit (touch u₀' d) i := by
  obtain ⟨l,f⟩ := d
  induction l with
  | zero =>
    exact ⟨e,le_rfl,fun _ p => p.elim id (by simp [occurs])⟩
  | succ l ih =>
    change Exact (enter (touch u₀' (l,f)) (f l - 1)) ∧ _
    refine ⟨ih.1.enter _,(enter_len ..).2.trans (Nat.succ_le_succ ih.2.1),?_⟩
    intro i h
    change hit (enter (touch u₀' (l,f)) (f l - 1)) i
    rw [ih.1.enter_hit]
    rcases h with v|⟨j,h,p⟩
    · exact .inl (ih.2.2 _ (.inl v))
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with a|rfl
    · exact .inl (ih.2.2 _ (.inr ⟨j,a,p⟩))
    · exact .inr (by change f j = i+1 at p;omega)

/-! Uniform charge for traversing a subfamily of adjacency lists without repetition. -/
theorem sum_degree (v : More base q t) (W : Finset ℕ) :
    ∑ i ∈ W, degree q i ≤ t := by
  simpa [degree,base,blank] using v.total W

theorem Simple.charge (e : Simple d) (v : More base q t) {f : ℕ → ℕ}
    (g : Function.Injective f) :
    NR53.Tape.expense d (fun i => degree q (f i)) ≤ t := by
  have h : Set.InjOn (fun i => f (d.2 i)) (range d.1) :=
    fun i a j b k => e i (mem_range.mp a) j (mem_range.mp b) (g k)
  have a := sum_degree v ((range d.1).image (fun i => f (d.2 i)))
  rw [sum_image h] at a
  exact a

theorem expand_le (q : Index) (d : Ids) :
    (expand q d).1.1 ≤ NR53.Tape.expense d (degree q) := by
  rcases d with ⟨l,f⟩
  induction l with
  | zero => simp [expand,NR53.Tape.fold,scan,blank,NR53.Tape.expense]
  | succ l ih =>
    change (full (expand q (l,f)) (q (f l)).1).1.1 ≤ _
    apply (gather_spec _ (expand_exact ..) _).2.1.trans
    apply (Nat.add_le_add_right ih _).trans
    simp only [NR53.Tape.expense,sum_range_succ,degree,le_refl]

theorem near_cost (v : More base q t) :
    degree q 0 ≤ t ∧ NR53.Tape.expense (q 0).1 (degree q) ≤ t := by
  refine ⟨by simpa using sum_degree v {0},?_⟩
  exact Simple.charge (d:=(q 0).1) (v.good good_base 0).1 v Function.injective_id

theorem expand_cost (v : More base q t) : listCost q (q 0).1 ≤ 2*t := by
  obtain ⟨a,b⟩ := near_cost v
  rw [listCost, NR53.Tape.expense, sum_add_distrib]
  simp only [sum_const,card_range,smul_eq_mul,mul_one]
  exact (Nat.add_le_add b a).trans_eq (two_mul t).symm

/-! A physical list covering every nonempty terminal query, without iterating through the entire ground set. -/
section
variable {dₐ : Alarm.Record} {Dₐ : I → Alarm.Record} {Wₐ : I → Shelf}

def nearbyList (m : ℕ) (d : Alarm.Record) (q : Index) :=
  touch (touch (roots m d) (q 0).1) (expand q (q 0).1).1

theorem nearby_exact (m : ℕ) (d : Alarm.Record) (q : Index) :
    Exact (nearbyList m d q) :=
  (touch_spec (touch_spec (roots_spec m d).1 _).1 _).1

theorem nearby_size (m : ℕ) (d : Alarm.Record) (v : More base q t) :
    (nearbyList m d q).1.1 ≤ 2*d.1 + 2*t := by
  have a := roots_spec m d
  have b := touch_spec a.1 (q 0).1
  have p := (touch_spec b.1 (expand q (q 0).1).1).2.1
  obtain ⟨e,f⟩ := near_cost v
  have c := (expand_le ..).trans f
  unfold degree at e
  unfold nearbyList
  have := a.2.1
  have := b.2.1
  omega

theorem nearby_listed (n : ℕ) (v : Evolves (seed m dₐ) q) :
    NR53.Front.Look.Listed n q (nearbyList m dₐ q).1 := by
  intro i l
  have a := touch_spec (roots_spec m dₐ).1 (q 0).1
  apply (touch_spec a.1 (expand q (q 0).1).1).2.2
  rcases v.support ((seed_more ..).good good_base) _ l with h|h|⟨j,e,r⟩
  · exact .inl (a.2.2 _ (.inl (roots_hit h)))
  · exact .inl (a.2.2 _ (.inr h))
  · exact .inr ((expand_hit ..).mpr ⟨j,e,r⟩)

/-! Cost of the reads, shifts, and single-entry insertions in the terminal enumeration. -/
theorem paid_roots (m : Paid F x N T) (d : Paid F x Dₐ T)
    (h : Budget T) (v : ∀ i, ((Dₐ i).1 : ℝ) ≤ T i) :
    Paid F x (fun i => roots (N i) (Dₐ i)) T := by
  apply (m.pair d).seq
  have z := Fixed.var (F:=F) (X:=((ℕ × Alarm.Record) × ℕ) × Shelf)
  have a := z.fst.fst
  have y := a.snd.snd.get z.fst.snd
  have r := Alarm.fixed_row y
  have f := (r.eq a.fst).by_test (.num 0) (r.inc (.num 1))
  exact Fixed.right.fst.payScan fixed_blank
    (fixed_enter (fixed_enter z.snd (f.dec (.num 1))) (Alarm.fixed_col y)) _ h v

theorem paid_touch (u : Paid F x Wₐ T) (d : Paid F x D T)
    (h : Budget T) (v : ∀ i, ((D i).1 : ℝ) ≤ T i) :
    Paid F x (fun i => touch (Wₐ i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun _ s j => enter s (j-1)) (U:=fun _ => 1)
    h (fun _ => le_rfl) d u (by simpa using v)
  exact (fixed_enter Fixed.right.fst (Fixed.right.snd.dec (.num 1))).paid _ (fun _ => le_rfl)

theorem paid_nearby (m : Paid F x N T) (d : Paid F x Dₐ T) (a : Paid F x Q T)
    (h : Budget T) (v : ∀ i, ((Dₐ i).1 : ℝ) ≤ T i)
    (g : ∀ i, (listCost (Q i) (Q i 0).1 : ℝ) ≤ T i) :
    Paid F x (fun i => nearbyList (N i) (Dₐ i) (Q i)) T := by
  have e : Paid F x (fun i => (Q i 0).1) T :=
    a.thenFixed (Fixed.var.get (.num 0)).fst h
  have r := paid_expand a e h g
  have y : ∀ i, (degree (Q i) 0 : ℝ) ≤ T i ∧
      ((expand (Q i) (Q i 0).1).1.1 : ℝ) ≤ T i := by
    intro i
    have s := g i
    rw [listCost,NR53.Tape.expense,sum_add_distrib] at s
    simp only [sum_const,card_range,smul_eq_mul,mul_one] at s
    refine ⟨(Nat.cast_le.mpr (Nat.le_add_left ..)).trans s,?_⟩
    exact (Nat.cast_le.mpr ((expand_le ..).trans (Nat.le_add_right ..))).trans s
  exact paid_touch (paid_touch (paid_roots m d h v) e h (fun i => (y i).1))
    r.fst h (fun i => (y i).2)

end

end NR53.Reserve.Bundle
