import Elementary15.Recipe
import NR53.InitLabReadAudit

/-!
# Derivations for flows with a read reserve

The input reserve q raises a unit read price to 1 + q.  A permanent
table is installed on strict copies.  A temporary one can use tables at
the old price but its consumer and the export copy pay the increased
price.  The baseline premise certifies the declared read budget at unit
price.  The other lookup premise inside a scope uses the current price.
Both describe the same table and each possible index.  Neither premise
executes a sweep over the address space.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Elementary
open NR53

variable {F : Type} [Field F] [DecidableEq F]

/-- Running a flow with input x and incoming reserve q produces output y
in t steps, with outgoing reserve b.  The two sides of a pair run in
sequence, passing on the reserve.  Only the chosen branch runs. -/
inductive Run : {A B : Type} → Flow F A B → ℕ → A → B → ℕ → ℕ → Prop where
  | core {A B : Type} {p : Code F A B} {q t : ℕ} {x : A} {y : B}
      (h : Exec p (1+q) x y t) :
      Run (.core p) q x y t q
  | seq {A B C : Type} {p : Flow F A B} {r : Flow F B C}
      {q a b s t : ℕ} {x : A} {y : B} {z : C}
      (left : Run p q x y s a) (right : Run r a y z t b) :
      Run (.seq p r) q x z (s+t) b
  | pair {A B C : Type} {p : Flow F A B} {r : Flow F A C}
      {q a b s t : ℕ} {x : A} {y : B} {z : C}
      (left : Run p q x y s a) (right : Run r a x z t b) :
      Run (.pair p r) q x (y,z) (s+t) b
  | yes {A B : Type} {test : Flow F A Bool} {p r : Flow F A B}
      {q a b s t : ℕ} {x : A} {y : B}
      (check : Run test q x true s a) (take : Run p a x y t b) :
      Run (.branch test p r) q x y (s+1+t) b
  | no {A B : Type} {test : Flow F A Bool} {p r : Flow F A B}
      {q a b s t : ℕ} {x : A} {y : B}
      (check : Run test q x false s a) (take : Run r a x y t b) :
      Run (.branch test p r) q x y (s+1+t) b
  | zero {A S : Type} {body : Flow F ((A × ℕ) × S) S} {q : ℕ} {x : A} {w : S} :
      Run (.loop body) q ((x,0),w) w 1 q
  | step {A S : Type} {body : Flow F ((A × ℕ) × S) S} {q a b s t i : ℕ}
      {x : A} {w u v : S}
      (prior : Run (.loop body) q ((x,i),w) u s a)
      (one : Run body a ((x,i),u) v t b) :
      Run (.loop body) q ((x,i+1),w) v (s+t+2) b
  | install {A B R : Type} {boundary : Scope.Seal F A} {g : ReadRecipe F R (A × ℕ) B}
      {q s t : ℕ} {x : Backing A R} {v : A} {r : Mem R} {y : Mem B}
      (project : Exec (ReadAudit.project boundary) (1+q) (x.1.1,x.2.2.1) v s)
      (copy : Exec (ReadAudit.copy F A R) (1+q) x r t)
      (lookup : ∀ i, ∃ t, Read g r 1 (1+x.2.2.2) (v,i) (y i) t ∧
        1+t ≤ 1+x.2.2.2) :
      Run (.install boundary g) q x y (s+t+4) (max q x.2.2.2)
  | inside {A B C : Type} {g : ReadRecipe F Unit (A × ℕ) B}
      {boundary : Scope.Seal F C} {p : Code F (A × Mem B) C}
      {q k s t : ℕ} {x : LocalInput A} {v : Mem B} {z y : C} {u : ℕ → ℕ}
      (slot : k = (1+q)*(1+x.2.2))
      (baseline : ∀ i, ∃ t, Read g (fun _ => ()) 1 (1+x.2.2) (x.1,i) (v i) t ∧
        1+t ≤ 1+x.2.2)
      (lookup : ∀ i, Read g (fun _ => ()) (1+q) k (x.1,i) (v i) (u i) ∧ 1+q+u i ≤ k)
      (body : Exec p k (x.1,v) z s)
      (project : Exec (ReadAudit.project boundary) k (z,x.2.1) y t) :
      Run (.inside g boundary p) q x y (s+t+4) q

variable {X Y : Type}

/-- Every valid evaluation has a derivation at the same cost, input
reserve, output and output reserve. -/
theorem run (p : Flow F X Y) (q : ℕ) (x : X) (ok : (p.run q x).valid) :
    Run p q x (p.run q x).val (p.run q x).ticks (p.run q x).extra := by
  induction p generalizing q with
  | core p => exact .core (exec p _ (Nat.le_add_right 1 q) x)
  | seq p r ih jh => exact .seq (ih _ _ ok.1) (jh _ _ ok.2)
  | pair p r ih jh => exact .pair (ih _ _ ok.1) (jh _ _ ok.2)
  | branch test p r check ih jh =>
    have h := check q x ok.1
    cases e : (test.run q x).val with
    | true =>
      rw [e] at h
      simp only [Flow.run,e,ite_true] at ok ⊢
      exact .yes h (ih _ _ ok.2)
    | false =>
      rw [e] at h
      simp only [Flow.run,e,Bool.false_eq_true,ite_false] at ok ⊢
      exact .no h (jh _ _ ok.2)
  | loop body ih =>
    rcases x with ⟨⟨x,n⟩,w⟩
    induction n with
    | zero => exact .zero
    | succ i h => exact .step (h ok.1) (ih _ _ ok.2)
  | @install A B R boundary g =>
    have project := exec (ReadAudit.project boundary) _ (Nat.le_add_right 1 q) (x.1.1,x.2.2.1)
    have copy := exec (ReadAudit.copy F A R) _ (Nat.le_add_right 1 q) x
    rw [ReadAudit.project_exact] at project
    rw [ReadAudit.copy_eq] at copy
    refine .install project copy (fun i => ?_)
    exact (read_unit _ _ _ _ _).mpr ⟨ok i,rfl⟩
  | inside g boundary p =>
    obtain ⟨out,ticks,extra,covers⟩ := ReadAudit.local_read ok
    choose u price using fun i => read _ _ _ _ (Nat.le_add_right 1 q) _ _ (covers i)
    have pos : 1 ≤ (1+q)*(1+x.2.2) :=
      Nat.mul_pos (Nat.le_add_right 1 q) (Nat.le_add_right 1 _)
    rw [out,ticks,extra]
    refine .inside rfl (fun i => ?_) price (exec p _ pos _) (exec (ReadAudit.project boundary) _ pos _)
    exact (read_unit _ _ _ _ _).mpr ⟨ok i,rfl⟩

/-- The initial reserve of a whole computation is zero. -/
theorem returns {p : Flow F X Y} {x : X} {y : Y} {t : ℕ} (r : p.Returns x y t) :
    ∃ b, Run p 0 x y t b := by
  rw [← r.2.1,← r.2.2]
  exact ⟨_,run p 0 x r.1⟩

end NR15.Elementary
