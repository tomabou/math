import NR15.Tier.SyPass
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

theorem skip (h : ¬Event A s g d) : rolledBack s g d = rolled s g :=
  ite_eq_right (fun x => h (.inl x))

theorem carry_same (q : Legal A s g d) (h : ¬Event A s g d)
    (z : g.1 = 1) :
    carry s g d = ((coil s).1 - d,(coil s).2) ∨ carry s g d = (0,0) ∧ (coil s).1 = 0 := by
  rw [carry,z,ite_eq_right (by decide),ite_eq_left rfl]
  split
  · exact .inl rfl
  next u =>
    refine .inr ⟨rfl,?_⟩
    by_contra p
    have a : expires s g := ⟨z,Nat.pos_of_ne_zero p⟩
    exact h (.inl ⟨a,le_antisymm (q.valid a) (not_lt.mp u)⟩)

theorem later_open (q : Legal A s g d) (h : ¬Event A s g d) :
    opens (step s g d) (after g) e ↔ opens s g (d+e) := by
  by_cases m : g.1 = 1
  · rcases carry_same q h m with y|⟨y,u⟩
    · simp only [opens,expires,after,m,step_coil,y,true_and]
      have n : 0 < (coil s).1 → d < (coil s).1 :=
        fun a => (q.valid ⟨m,a⟩).lt_of_ne (fun f => h (.inl ⟨⟨m,a⟩,f⟩))
      omega
    simp [opens,expires,y,u]
  simp [opens,expires,after,m]

theorem carry_comp (q : Legal A s g d) (h : ¬Event A s g d) :
    carry (step s g d) (after g) e = carry s g (d+e) := by
  by_cases m : g.1 = 0
  · simp [carry,after,m]
  by_cases f : g.1 = 1
  · have b := carry_same q h f
    simp only [carry,step_coil,after,f,one_ne_zero,↓reduceIte] at b ⊢
    split_ifs <;> simp_all only [Prod.mk.injEq] <;> first | omega | simp_all [Nat.sub_sub]
  by_cases y : g.2 = 0
  · simp only [carry,step_coil,after,f,m,y,ne_eq,not_true_eq_false,↓reduceIte]
    by_cases n : (coil s).1 = 0
    · simp [n]
    simp [n,add_assoc]
  simp [carry,after,f,m,y,q.pos.ne']

theorem step_comp (q : Legal A s g d) (h : ¬Event A s g d) :
    step (step s g d) (after g) e = step s g (d+e) := by
  refine Prod.ext (Nat.add_assoc _ _ _) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · change left (step (step s g d) (after g) e) = left (step s g (d+e))
    rw [step_left,step_left,step_left,show first (after g) = first g from rfl,total_comp]
  · change right (step (step s g d) (after g) e) = right (step s g (d+e))
    rw [step_right,step_right,show last (after g) = last g from rfl,rolledBack,later_open q h,
      show rolled (step s g d) (after g) = total (rolled s g) (last g) d from by
        rw [rolled,show (after g).2 = 0 from rfl,shear_zero,step_right,skip h],rolledBack]
    split
    · rw [step_left,step_coil]
      next a =>
        have w := (carry_same q h a.1.1).resolve_right
          (fun v => (Nat.ne_of_gt a.1.2) v.2)
        rw [w,shear_total,total_comp]
    rw [total_comp]
  exact carry_comp q h

end NR15.Solo
