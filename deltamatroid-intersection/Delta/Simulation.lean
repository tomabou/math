module

public import Delta.Rect

/-!
Changing the representation of a scalar. A macro for multiplication of
square matrices is allowed only inside a proof. Interpretation must replace
it by a program over individual input-field cells.
-/
@[expose] public section

namespace Delta
open View Matrix
noncomputable section
variable {X Y K F ι : Type*} [Field K] [Field F]

def HaveDigits (d : K → ι → F) (Δ : View Y F) (a : Y → K) : Prop :=
  ∀ i, Δ.Has fun y => d (a y) i

def HaveArray {I J : Type*} (d : K → ι → F) (Δ : View Y F) (A : Y → Matrix I J K) : Prop :=
  ∀ i j, HaveDigits d Δ fun y => A y i j

omit [Field K] in
theorem HaveDigits.mono {d : K → ι → F} {Γ Δ : View Y F} {a : Y → K}
    (e : HaveDigits d Γ a) (h : Γ ≤ Δ) : HaveDigits d Δ a :=
  fun i => (e i).mono h

def UniformZero (Δ : View Y F) (f : Y → K) :=
  (∀ y, Δ.live y → f y = 0) ∨ (∀ y, Δ.live y → f y ≠ 0)

structure Sim (Δ₀ : View Y F) (r : Rate) (d : K → ι → F) (H : ℕ) : Prop where
  z : HaveDigits d Δ₀ 0
  o : HaveDigits d Δ₀ 1
  arith : ∀ {Δ}, Δ₀ ≤ Δ → ∀ op : Op, ∀ {a b}, HaveDigits d Δ a → HaveDigits d Δ b →
    Plan raw Δ H fun Θ => HaveDigits d Θ (fun y => op.act (a y) (b y))
  test : ∀ {Δ}, Δ₀ ≤ Δ → ∀ {a}, HaveDigits d Δ a → Plan raw Δ H fun Θ => UniformZero Θ a
  square : ∀ {Δ}, Δ₀ ≤ Δ → ∀ {b}, 0 < b → b ≤ r.limit →
    ∀ {A B : Y → Matrix (Fin b) (Fin b) K}, HaveArray d Δ A → HaveArray d Δ B →
    Plan raw Δ (H*(r.price*b*b)) fun Θ => HaveArray d Θ (fun y => A y * B y)

structure Models (Γ : View X K) (Δ : View Y F) (g : Y → X) (d : K → ι → F) : Prop where
  live : ∀ y, Δ.live y → Γ.live (g y)
  has : ∀ x, Γ.Has x → HaveDigits d Δ (x ∘ g)

variable {Δ₀ Δ Θ : View Y F} {Γ : View X K} {g : Y → X} {d : K → ι → F} {r : Rate} {H : ℕ}

theorem Sim.models (s : Sim Δ₀ r d H) (h : Δ₀ ≤ Δ)
    (hl : ∀ y, Δ.live y → Γ.live (g y))
    (e : ∀ x, Γ.data x → HaveDigits d Δ (x ∘ g)) : Models Γ Δ g d := by
  refine ⟨hl, ?_⟩
  rintro x ⟨a, rfl|rfl|ha, he⟩ i
  · exact ((s.z i).mono h).congr fun y hy => congrArg (fun t => d t i) (he _ (hl y hy))
  · exact ((s.o i).mono h).congr fun y hy => congrArg (fun t => d t i) (he _ (hl y hy))
  · exact (e _ ha i).congr fun y hy => congrArg (fun t => d t i) (he _ (hl y hy))

theorem Models.mono (s : Models Γ Δ g d) (h : Δ ≤ Θ) : Models Γ Θ g d :=
  ⟨fun _ hw => s.live _ (h.1 _ hw), fun _ hx => (s.has _ hx).mono h⟩

theorem Plan.interpret {P : View X K → Prop} {n : ℕ} (p : Plan r Γ n P)
    (s : Sim Δ₀ r d H) (h : Δ₀ ≤ Δ) (e : Models Γ Δ g d) :
    Plan raw Δ (H*n) fun Θ => ∃ Λ, Γ ≤ Λ ∧ P Λ ∧ Models Λ Θ g d := by
  induction p generalizing Δ with
  | done hp => exact Plan.pure ⟨_, le_rfl, hp, e⟩
  | @op Γ _ n a b op ha hb _ ih =>
    rw [mul_add, mul_one]
    refine (s.arith h op (e.has _ ha) (e.has _ hb)).bind ?_
    intro Θ ht hv
    have he : Models (Γ.push fun w => op.act (a w) (b w)) Θ g d := by
      refine s.models (h.trans ht) (e.mono ht).live ?_
      rintro _ (rfl|hd)
      · exact hv
      · exact (e.mono ht).has _ (Γ.read hd)
    exact (ih (h.trans ht) he).post fun _ _ ⟨Λ,el,pl,ml⟩ =>
      ⟨Λ,(le_push _ _).trans el,pl,ml⟩
  | @test Γ _ n a ha _ _ iy ino =>
    rw [mul_add, mul_one]
    refine (s.test h (e.has _ ha)).bind ?_
    intro Θ ht hz
    have go (p : X → Prop) (hp : ∀ y, Θ.live y → p (g y)) : Models (Γ.cut p) Θ g d :=
      ⟨fun y hy => ⟨(e.mono ht).live y hy, hp y hy⟩, fun x hx =>
        (s.models (Γ := Γ.cut p) (g := g) (h.trans ht)
          (fun y hy => ⟨(e.mono ht).live y hy, hp y hy⟩)
          (fun _ hn => (e.mono ht).has _ (Γ.read hn))).has x hx⟩
    rcases hz with hz|hz
    · exact (iy (h.trans ht) (go _ hz)).post fun _ _ ⟨Λ,el,pl,ml⟩ =>
        ⟨Λ,(le_cut _ _).trans el,pl,ml⟩
    · exact (ino (h.trans ht) (go _ hz)).post fun _ _ ⟨Λ,el,pl,ml⟩ =>
        ⟨Λ,(le_cut _ _).trans el,pl,ml⟩
  | @square Γ _ n b hb hl A B ha hc _ ih =>
    rw [mul_add]
    refine (s.square h hb hl (A := A ∘ g) (B := B ∘ g)
      (fun i j => e.has _ (ha i j)) (fun i j => e.has _ (hc i j))).bind ?_
    intro Θ ht hv
    have he : Models (Γ.block (cells fun w => A w * B w)) Θ g d := by
      refine s.models (h.trans ht) (e.mono ht).live ?_
      rintro _ (⟨⟨i,j⟩,rfl⟩|hd)
      · exact hv i j
      · exact (e.mono ht).has _ (Γ.read hd)
    exact (ih (h.trans ht) he).post fun _ _ ⟨Λ,el,pl,ml⟩ =>
      ⟨Λ,(le_block _ _).trans el,pl,ml⟩
  | weaken _ hnm ih => exact (ih h e).weaken (Nat.mul_le_mul_left _ hnm)

/-- The multiplication premise is itself a certificate on the entire
space of input pairs, in the language without a square-product rule. -/
abbrev Sq (F : Type*) (b : ℕ) := Matrix (Fin b) (Fin b) F

def sqInput {b : ℕ} (z : Sq F b × Sq F b) (i : Bool × Fin b × Fin b) : F :=
  if i.1 then z.1 i.2.1 i.2.2 else z.2 i.2.1 i.2.2

def Square (F : Type*) [Field F] (r : Rate) : Prop :=
  ∀ b, 0 < b → b ≤ r.limit →
    BuildMat raw (Plan.initial (sqInput (F := F) (b := b))) (r.price*b*b) (fun z => z.1*z.2)

def single (f : F) (_ : Unit) := f

theorem sim_single (Γ : View X F)
    (m : ∀ {Λ : View X F} {b}, 0 < b → b ≤ r.limit →
      ∀ {A B : X → Sq F b}, Λ.Mat A → Λ.Mat B →
      BuildMat raw Λ (r.price*b*b) fun x => A x * B x) :
    Sim Γ r single 1 where
  z _ := Γ.zero
  o _ := Γ.one
  arith _ op _ _ ha hb := (basic op (ha ()) (hb ())).post fun _ _ ht _ => ht
  test _ _ ha := Plan.test (n := 0) (ha ()) (Plan.done (.inl fun _ h => h.2))
    (Plan.done (.inr fun _ h => h.2))
  square _ _ hb hl _ _ ha hc := by
    rw [one_mul]
    exact (m hb hl (fun i j => ha i j ()) (fun i j => hc i j ())).post fun _ _ h i j _ => h i j

theorem Square.apply {Γ' : View X F} (m : Square F r) {b : ℕ} (hb : 0 < b) (hl : b ≤ r.limit)
    {A B : X → Sq F b} (ha : Γ'.Mat A) (hc : Γ'.Mat B) :
    BuildMat raw Γ' (r.price*b*b) fun x => A x * B x := by
  let g := fun x => (A x, B x)
  have s := sim_single (r := raw) Γ' (by intro _ b hp hl; exact absurd (hp.trans_le hl) (Nat.lt_irrefl 0))
  have mt : Models (Plan.initial (sqInput (F := F) (b := b))) Γ' g single := by
    apply s.models le_rfl (by simp [Plan.initial])
    rintro _ ⟨⟨t,i,j⟩,rfl⟩ _
    cases t
    · exact hc i j
    · exact ha i j
  have hh := (m b hb hl).interpret s le_rfl mt
  rw [one_mul] at hh
  exact hh.post fun _ _ ⟨_,_,hx,he⟩ i j => he.has _ (hx i j) ()

theorem Square.sim (m : Square F r) (Γ : View X F) : Sim Γ r single 1 :=
  sim_single Γ fun {_ _} hb hl {_ _} => m.apply hb hl

theorem Plan.lower {P : View X F → Prop} {Γ : View X F} {n : ℕ}
    (p : Plan r Γ n P) (m : Square F r)
    (up : ∀ Λ Θ, Λ ≤ Θ → P Λ → P Θ) : Plan raw Γ n P := by
  have e : Models Γ Γ id single := ⟨fun _ => id, fun _ h _ => h⟩
  have z := p.interpret (m.sim Γ) le_rfl e
  rw [one_mul] at z
  exact z.post fun _ _ ⟨_,_,h,hk⟩ => up _ _ ⟨hk.live, fun _ hx => hk.has _ hx ()⟩ h

def cubic (n : ℕ) : Rate := ⟨n, 2*n+1, by omega⟩

theorem square_cubic (F : Type*) [Field F] (n : ℕ) : Square F (cubic n) := by
  intro b _ hb
  let Γ := Plan.initial (sqInput (F := F) (b := b))
  have ha : Γ.Mat Prod.fst := fun i j => Γ.read ⟨(true,i,j),rfl⟩
  have hc : Γ.Mat Prod.snd := fun i j => Γ.read ⟨(false,i,j),rfl⟩
  refine (school ha hc).weaken ?_
  simp only [Fintype.card_fin, cubic] at *
  rw [show b*b*(b*2) = (2*b)*b*b by ring]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

end
end Delta
