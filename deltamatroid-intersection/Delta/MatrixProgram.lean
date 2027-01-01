module

public import Delta.Exponent

/-!
Square matrix multiplication in the same language as the end-to-end
algorithm. The output locations are static on each branch. Each returned
matrix entry is read once and written once. Both directions of the
translation to internal certificates are proved here.
-/
@[expose] public section

namespace Delta
noncomputable section
open View

variable {F X ι : Type*} [Field F] {b n : ℕ} {Γ : View X F}

abbrev Outputs (ι : Type*) (b : ℕ) := Sq (Source ι) b
abbrev SquareProgram (b : ℕ) :=
  Code (Bool × Fin b × Fin b) (Outputs (Bool × Fin b × Fin b) b)

def produce (a : Outputs ι b) (r : ι → F) (s : ℕ → F) : Timed (Sq F b) :=
  (copyCells 0 (fun p : Fin b × Fin b => (a p.1 p.2).get r s) Finset.univ.toList).bind
    fun f => Timed.ret (Matrix.of fun i j => f (i,j))

theorem produce_eq (a : Outputs ι b) (r : ι → F) (s : ℕ → F) :
    produce a r s = ⟨Matrix.of fun i j => (a i j).get r s, 2*b*b⟩ := by
  simp [produce,copy_all,Timed.bind,Timed.ret,mul_assoc]

def SquareProgram.execute [DecidableEq F] (p : SquareProgram b) (A B : Sq F b) : Timed (Sq F b) :=
  p.evalWith produce (sqInput (A,B)) (fun _ => 0)

variable [DecidableEq F]

theorem materialize {input : X → ι → F} {A : X → Sq F b}
    (h : BuildMat raw (Plan.initial input) n A) :
    ∃ p : Code ι (Outputs ι b), ∀ w,
      let u := p.evalWith produce (input w) (fun _ => 0)
      u.value = A w ∧ u.cost ≤ 5*n + 2*b*b := by
  have hleaf : ∀ (Λ : View X F) s, Plan.initial input ≤ Λ → Λ.Mat A →
      Plan.Realized Λ input s → ∃ a : Outputs ι b, ∀ w, Λ.live w →
        let u := produce a (input w) (s w)
        u.value = A w ∧ u.cost ≤ 2*b*b := by
    intro Λ s _ ha hs
    choose addr he using fun i j => hs _ (ha i j)
    refine ⟨Matrix.of addr,fun w hw => ?_⟩
    rw [produce_eq]
    exact ⟨Matrix.ext fun i j => he i j w hw,le_rfl⟩
  obtain ⟨p,hp⟩ := h.realizeWith input _ (Plan.initial_realized input)
    (2*b*b) produce (fun w B => B = A w) hleaf
  exact ⟨p,fun w => hp w trivial⟩

omit [DecidableEq F] in
private theorem source_has (r : X → ι → F) (s : X → ℕ → F)
    (hr : ∀ i, Γ.Has fun w => r w i) (hs : ∀ i, Γ.Has fun w => s w i) (a : Source ι) :
    Γ.Has fun w => a.get (r w) (s w) := by
  cases a with
  | input i => exact hr i
  | slot i => exact hs i
  | zero => exact Γ.zero
  | one => exact Γ.one

/-- Symbolic execution of a square program. A bound on the actual cost
suffices even when dead branches of the program are arbitrarily long. -/
theorem reflectProgram (p : Code ι (Outputs ι b)) (r : X → ι → F) (s : X → ℕ → F)
    (hr : ∀ i, Γ.Has fun w => r w i) (hs : ∀ i, Γ.Has fun w => s w i)
    (hc : ∀ w, Γ.live w → (p.evalWith produce (r w) (s w)).cost ≤ n) :
    BuildMat raw Γ n (fun w => (p.evalWith produce (r w) (s w)).value) := by
  induction p generalizing Γ s n with
  | stop a =>
    simp only [Code.evalWith,produce_eq]
    exact Plan.pure fun i j => source_has r s hr hs (a i j)
  | «calc» o a d k ih =>
    let x w := a.get (r w) (s w)
    let y w := d.get (r w) (s w)
    let f w := o.act (x w) (y w)
    have hc' (w) (hw : Γ.live w) :
        (o.step (r w) (s w) a d).cost +
        (k.evalWith produce (r w) (pushed (s w) (f w))).cost ≤ n := by
      simpa only [Code.evalWith,Timed.bind,(o.step_spec _ _ _ _).1,f,x,y] using hc w hw
    by_cases h : ∃ w, Γ.live w
    · obtain ⟨w,hw⟩ := h
      have hn : 1+(n-1) ≤ n := by have := hc' w hw; have := (o.step_spec (r w) (s w) a d).2.1; omega
      refine Plan.weaken (Plan.op o (source_has r s hr hs a) (source_has r s hr hs d) ?_) hn
      have hpush := le_push Γ f
      have hs' : ∀ i, (Γ.push f).Has (fun w => pushed (s w) (f w) i) := by
        rintro (_|i)
        · exact pushed_has _ _
        · exact (hs i).mono hpush
      refine (ih _ (fun i => (hr i).mono hpush) hs' (n := n-1) ?_).congr ?_
      · intro v hv
        have := hc' v hv
        have := (o.step_spec (r v) (s v) a d).2.1
        omega
      · intro v _
        simp only [Code.evalWith,Timed.bind,(o.step_spec _ _ _ _).1,x,y,f]
    · exact Plan.pure fun _ _ => Γ.zero.congr fun w hw => (h ⟨w,hw⟩).elim
  | test a yes no iy ino =>
    by_cases h : ∃ w, Γ.live w
    · obtain ⟨w,hw⟩ := h
      have hn : 1+(n-1) ≤ n := by
        have := hc w hw
        simp only [Code.evalWith,Source.check_eq,Timed.bind] at this
        omega
      refine Plan.weaken (Plan.branch (source_has r s hr hs a) ?_ ?_) hn
      · intro Δ hΔ he
        refine (iy _ (fun i => (hr i).mono hΔ) (fun i => (hs i).mono hΔ) (n := n-1) ?_).congr ?_
        · intro v hv
          have := hc v (hΔ.1 _ hv)
          simp only [Code.evalWith,Source.check_eq,Timed.bind,he v hv,decide_true,↓reduceIte] at this
          omega
        · intro v hv
          simp [Code.evalWith,Source.check_eq,Timed.bind,he v hv]
      · intro Δ hΔ he
        refine (ino _ (fun i => (hr i).mono hΔ) (fun i => (hs i).mono hΔ) (n := n-1) ?_).congr ?_
        · intro v hv
          have := hc v (hΔ.1 _ hv)
          simp only [Code.evalWith,Source.check_eq,Timed.bind,he v hv,decide_false,Bool.false_eq_true,↓reduceIte] at this
          omega
        · intro v hv
          simp [Code.evalWith,Source.check_eq,Timed.bind,he v hv]
    · exact Plan.pure fun _ _ => Γ.zero.congr fun w hw => (h ⟨w,hw⟩).elim

/-- The only algorithmic hypothesis for a specified multiplication exponent.
The same program must return the whole product within budget on all pairs. -/
def MulProgram (F : Type*) [Field F] [DecidableEq F] (ω C : ℝ) : Prop :=
  ∀ b : ℕ, 0 < b → ∃ p : SquareProgram b, ∀ A B : Sq F b,
    let y := p.execute A B
    y.value = A*B ∧ (y.cost:ℝ) ≤ C*(b:ℝ)^ω

variable {ω C : ℝ}

theorem MulProgram.certified (mult : MulProgram F ω C) (hC : 0 ≤ C) :
    SquareTime F ω C := by
  intro b hb
  obtain ⟨p,hp⟩ := mult b hb
  refine ⟨⌊C*(b:ℝ)^ω⌋₊,Nat.floor_le (mul_nonneg hC (Real.rpow_nonneg (by positivity) _)),?_⟩
  refine (reflectProgram p sqInput (fun _ _ => 0)
    (Γ := Plan.initial sqInput) (fun i => View.read _ ⟨i,rfl⟩) (fun _ => View.zero _)
    (n := ⌊C*(b:ℝ)^ω⌋₊) ?_).congr ?_
  · exact fun z _ => Nat.le_floor (hp z.1 z.2).2
  · exact fun z _ => (hp z.1 z.2).1

theorem SquareTime.concrete (mult : SquareTime F ω C) (hω : 2 ≤ ω) :
    MulProgram F ω (5*C+2) := by
  intro b hb
  obtain ⟨n,hn,ht⟩ := mult b hb
  obtain ⟨p,hp⟩ := materialize ht
  refine ⟨p,fun A B => ⟨(hp (A,B)).1,?_⟩⟩
  refine ((Nat.cast_le (α := ℝ)).mpr (hp (A,B)).2).trans ?_
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have he := Real.rpow_le_rpow_of_exponent_le hb' hω
  rw [Real.rpow_two] at he
  push_cast
  linarith

/-- Schoolbook multiplication, including all output writes. -/
theorem cubic_program (F : Type*) [Field F] [DecidableEq F] : MulProgram F 3 17 := by
  convert (cubic_time F).concrete (by norm_num) using 1
  norm_num

end
end Delta
