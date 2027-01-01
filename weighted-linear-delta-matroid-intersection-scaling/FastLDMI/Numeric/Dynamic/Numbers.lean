import FastLDMI.Numeric.Dynamic.Scale

/-!
# Arithmetic used to select the band parameters

Only doubling and multiplication are needed for the reciprocal
power and its comparison. Both the degree D and the multiplier
of the logarithm are compile-time constants.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Machine Dispatch Scaling

variable {A : Type} {f : A → ℕ} {n M u R D ρ C : ℕ}

def power (p : Prog f) : (d : ℕ) → Prog (fun x => f x ^ d)
  | 0 => (Prog.low 1).cast (by simp)
  | d+1 => ((power p d).times p).cast (by simp [pow_succ])

theorem power_size (p : Prog f) (d : ℕ) :
    (power p d).bound = 1 + d*(p.bound + 4) := by
  induction d with
  | zero => rw [Nat.zero_mul]; rfl
  | succ d ih =>
    change (power p d).bound + p.bound + 2 + 1 + 1 = _
    rw [ih]
    ring

def literal (A : Type) : (a : ℕ) → Prog (fun _ : A => a)
  | 0 => Prog.low 0
  | a+1 => Prog.plus (literal A a) (Prog.low 1)

theorem literal_size (A : Type) (a : ℕ) : (literal A a).bound = 1+5*a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    change (literal A a).bound + 1 + 2 + 1 + 1 = _
    rw [ih]
    omega

def ceiling (n v : ℕ) :=
  (List.finRange n).foldl (fun i _ => if i*i < v then i+1 else i) 1

def ceilingCode (n : ℕ) : Prog (ceiling n) :=
  Prog.forward n (Prog.low 1) (Prog.branch
    (Prog.lt (Prog.times Prog.right Prog.right) Prog.left.fst)
    (Prog.plus Prog.right (Prog.low 1)) Prog.right)

def roof (n D v : ℕ) :=
  (List.finRange n).foldl (fun i _ => if i^D < v then 2*i else i) 1

def roofCode (n D : ℕ) : Prog (roof n D) :=
  Prog.forward n (Prog.low 1) (Prog.branch
    (Prog.lt (power Prog.right D) Prog.left.fst)
    (Prog.times (Prog.low 2) Prog.right) Prog.right)

def counter (n v : ℕ) :=
  (List.finRange n).foldl (fun p _ => if 2*p.1 ≤ v then (2*p.1,p.2+1) else p) (1,1)

def counterCode (n : ℕ) : Prog (counter n) :=
  let twice := Prog.times (Prog.low 2) (Prog.right (A:=ℕ × Fin n) (B:=ℕ × ℕ)).fst
  Prog.forward n (Prog.pair (Prog.low 1) (Prog.low 1)) (Prog.branch
    (Prog.le twice Prog.left.fst)
    (Prog.pair twice (Prog.plus Prog.right.snd (Prog.low 1))) Prog.right)

theorem ceiling_spec {v : ℕ} (pos : 0 < v) (hi : v ≤ n) :
    v ≤ (ceiling n v)^2 ∧ (ceiling n v)^2 ≤ 4*v ∧ ceiling n v ≤ v := by
  have scan (is : List (Fin n)) :
      let a := is.foldl (fun i _ => if i*i < v then i+1 else i) 1
      (v ≤ a^2 ∨ a = is.length+1) ∧ a^2 ≤ 4*v ∧ a ≤ v := by
    induction is using List.reverseRecOn with
    | nil => simp; omega
    | append_singleton is i ih =>
      rw [List.foldl_append,List.length_append,List.length_singleton]
      dsimp only [List.foldl_cons,List.foldl_nil] at ih ⊢
      split
      next h =>
        let a := is.foldl (fun i _ => if i*i < v then i+1 else i) 1
        have ha : a ≤ a^2 := Nat.le_self_pow (by decide) _
        have hl : a^2 < v := by rw [pow_two]; exact h
        change (_ ∨ a+1 = _) ∧ (a+1)^2 ≤ _ ∧ a+1 ≤ _
        have he : a = is.length + 1 := ih.1.resolve_left (Nat.not_le_of_lt hl)
        refine ⟨Or.inr (congrArg Nat.succ he),?_,by omega⟩
        rw [add_sq]
        omega
      next h =>
        refine ⟨Or.inl ?_,ih.2⟩
        rw [pow_two]
        omega
  have a := scan (List.finRange n)
  rw [List.length_finRange] at a
  change (v ≤ (ceiling n v)^2 ∨ ceiling n v = n+1) ∧ _ at a
  exact ⟨a.1.resolve_right (by have : ceiling n v ≤ v := a.2.2; omega),a.2⟩

theorem roof_spec (pos : 0 < n) (degree : 0 < D) :
    n ≤ (roof n D n)^D ∧ (roof n D n)^D ≤ 2^D*n := by
  have scan (is : List (Fin n)) :
      let a := is.foldl (fun i _ => if i^D < n then 2*i else i) 1
      (n ≤ a^D ∨ a = 2^is.length) ∧ a^D ≤ 2^D*n := by
    induction is using List.reverseRecOn with
    | nil =>
      have := Nat.mul_pos (Nat.pow_pos (n:=D) (by decide : 0 < 2)) pos
      simp only [List.foldl_nil,List.length_nil,pow_zero,one_pow]
      exact ⟨Or.inr trivial,this⟩
    | append_singleton is i ih =>
      rw [List.foldl_append,List.length_append,List.length_singleton,pow_succ']
      dsimp only [List.foldl_cons,List.foldl_nil] at ih ⊢
      split
      next h =>
        have e := ih.1.resolve_left (Nat.not_le_of_lt h)
        refine ⟨Or.inr (congrArg (2*·) e),?_⟩
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ h.le
      next h => exact ⟨Or.inl (by omega),ih.2⟩
  have a := scan (List.finRange n)
  rw [List.length_finRange] at a
  change (n ≤ (roof n D n)^D ∨ roof n D n = 2^n) ∧ _ at a
  refine ⟨a.1.elim id ?_,a.2⟩
  intro eq
  rw [eq]
  exact (Nat.lt_two_pow_self).le.trans (Nat.le_self_pow degree.ne' _)

theorem counter_eq : (counter n n).2 = bits n := by
  have scan (is : List (Fin n)) :
      let p := is.foldl (fun p _ => if 2*p.1 ≤ n then (2*p.1,p.2+1) else p) (1,1)
      p.1 = 2^(p.2-1) ∧ 0 < p.2 ∧
        p.1 = is.foldl (fun i _ => if 2*i ≤ n then 2*i else i) 1 := by
    induction is using List.reverseRecOn with
    | nil => simp
    | append_singleton is i ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
      rw [← ih.2.2]
      split
      · exact ⟨by rw [ih.1,Nat.add_sub_cancel,← Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel ih.2.1],
          Nat.succ_pos _,rfl⟩
      · exact ⟨ih.1,ih.2.1,rfl⟩
  obtain ⟨e,pos,h⟩ := scan (List.finRange n)
  change (counter n n).1 = Zone.doubling n n at h
  rw [Zone.doubling_eq le_rfl,Zone.floor] at h
  change (counter n n).1 = 2^((counter n n).2-1) at e
  change 0 < (counter n n).2 at pos
  have eq := Nat.pow_right_injective (by decide : 1 < 2) (e.symm.trans h)
  unfold bits
  omega

end FastLDMI.Numeric.Dynamic.Margin
