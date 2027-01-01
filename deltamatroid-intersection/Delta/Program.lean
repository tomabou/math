module

public import Delta.Model

/-! Composition and semantic soundness of the program construction rules. -/
@[expose] public section

namespace Delta
noncomputable section
open View

variable {F X Y ι : Type*} [Field F] {Γ Δ : View X F}
variable {P Q : View X F → Prop} {n m : ℕ} {r : Rate}

namespace Plan

theorem pure (h : P Γ) : Plan r Γ n P := (done h).weaken (Nat.zero_le _)

theorem bind (t : Plan r Γ n P)
    (f : ∀ Δ, Γ ≤ Δ → P Δ → Plan r Δ m Q) : Plan r Γ (n+m) Q := by
  induction t with
  | done h => rw [zero_add]; exact f _ le_rfl h
  | op o ha hb _ ih =>
    rw [add_assoc]
    exact op o ha hb (ih fun _ h => f _ ((le_push _ _).trans h))
  | test ha _ _ iy ino =>
    rw [add_assoc]
    exact test ha (iy fun _ h => f _ ((le_cut _ _).trans h))
      (ino fun _ h => f _ ((le_cut _ _).trans h))
  | square hb hl ha hc _ ih =>
    rw [add_assoc]
    exact square hb hl ha hc (ih fun _ h => f _ ((le_block _ _).trans h))
  | weaken _ h ih => exact (ih f).weaken (Nat.add_le_add_right h _)

theorem post (t : Plan r Γ n P)
    (f : ∀ Δ, Γ ≤ Δ → P Δ → Q Δ) : Plan r Γ n Q := by
  simpa using t.bind (m := 0) (fun Δ h p => done (f Δ h p))

theorem frame (t : Plan r Γ n P) (h : Γ ≤ Δ)
    (post : ∀ Λ Θ, Λ ≤ Θ → P Λ → Q Θ) : Plan r Δ n Q := by
  induction t generalizing Δ with
  | done p => exact done (post _ _ h p)
  | op o ha hb _ ih =>
    refine op o (ha.mono h) (hb.mono h) (ih ?_ post)
    exact push_le (h.trans (le_push _ _)) (pushed_has _ _)
  | test ha _ _ iy ino =>
    refine test (ha.mono h) (iy ?_ post) (ino ?_ post) <;>
      exact cut_le (h.trans (le_cut _ _)) (fun _ hw => hw.2)
  | square hb hl ha hc _ ih =>
    refine square hb hl (ha.mono h) (hc.mono h) (ih ?_ post)
    exact block_le (h.trans (le_block _ _)) (block_has _ _)
  | weaken _ hh ih => exact (ih h post).weaken hh

theorem lift (t : Plan r Γ n P) (h : Γ ≤ Δ) (hp : ∀ Λ Θ, Λ ≤ Θ → P Λ → P Θ) :
    Plan r Δ n P := t.frame h hp

theorem branch {x : X → F} (hx : Γ.Has x)
    (yes : ∀ Δ, Γ ≤ Δ → (∀ w, Δ.live w → x w = 0) → Plan r Δ n P)
    (no : ∀ Δ, Γ ≤ Δ → (∀ w, Δ.live w → x w ≠ 0) → Plan r Δ n P) :
    Plan r Γ (1+n) P :=
  test hx (yes _ (le_cut _ _) (fun _ hw => hw.2)) (no _ (le_cut _ _) (fun _ hw => hw.2))

/-- For each live input, values of the available signals are in fixed
scalar cells. Locations cannot depend on the unknown input within a branch. -/
def Realized (Γ : View X F) (input : X → ι → F) (stk : X → ℕ → F) : Prop :=
  ∀ x, Γ.Has x → ∃ a : Source ι, ∀ w, Γ.live w → a.get (input w) (stk w) = x w

private theorem realized_of {input : X → ι → F} {stk : X → ℕ → F}
    (h : ∀ x, Γ.data x → ∃ a : Source ι, ∀ w, Γ.live w → a.get (input w) (stk w) = x w) :
    Realized Γ input stk := by
  rintro x ⟨y, rfl|rfl|hy, he⟩
  · exact ⟨.zero, he⟩
  · exact ⟨.one, he⟩
  · obtain ⟨a,ha⟩ := h _ hy
    exact ⟨a, fun w hw => (ha w hw).trans (he w hw)⟩

private theorem Realized.cut {input : X → ι → F} {stk : X → ℕ → F}
    (h : Realized Γ input stk) (p) : Realized (Γ.cut p) input stk := by
  apply realized_of
  intro x hx
  obtain ⟨a, ha⟩ := h _ (Γ.read hx)
  exact ⟨a, fun w hw => ha w hw.1⟩

private theorem Realized.push {input : X → ι → F} {stk : X → ℕ → F}
    (h : Realized Γ input stk) (x) :
    Realized (Γ.push x) input (fun w => pushed (stk w) (x w)) := by
  apply realized_of
  rintro _ (rfl|hx)
  · exact ⟨.slot 0, by intros; rfl⟩
  · obtain ⟨a,ha⟩ := h _ (Γ.read hx)
    cases a with
    | zero => exact ⟨.zero, ha⟩
    | one => exact ⟨.one, ha⟩
    | input i => exact ⟨.input i, ha⟩
    | slot i => exact ⟨.slot (i+1), ha⟩

/-- Extraction with a fixed terminal operation. The terminal charge must
itself be justified for the actual addresses produced at every leaf. -/
theorem realizeWith {Z : Type*} [DecidableEq F] (t : Plan raw Γ n P)
    (input : X → ι → F) (stk : X → ℕ → F) (h : Realized Γ input stk)
    (pay : ℕ) (leaf : Y → (ι → F) → (ℕ → F) → Timed Z) (spec : X → Z → Prop)
    (finish : ∀ Λ s, Γ ≤ Λ → P Λ → Realized Λ input s → ∃ y, ∀ w, Λ.live w →
      let u := leaf y (input w) (s w)
      spec w u.value ∧ u.cost ≤ pay) :
    ∃ c : Code ι Y, ∀ w, Γ.live w →
      let u := c.evalWith leaf (input w) (stk w)
      spec w u.value ∧ u.cost ≤ 5*n + pay := by
  induction t generalizing stk with
  | done p =>
    obtain ⟨y,hy⟩ := finish _ stk le_rfl p h
    exact ⟨.stop y, fun w hw => by simpa [Code.evalWith] using hy w hw⟩
  | @op Γ _ n a b o ha hb _ ih =>
    obtain ⟨i,hi⟩ := h _ ha
    obtain ⟨j,hj⟩ := h _ hb
    obtain ⟨k,hk⟩ := ih _ (h.push _) fun Λ s e => finish _ s ((le_push _ _).trans e)
    refine ⟨.calc o i j k, fun w hw => ?_⟩
    have hh := hk w hw
    have hc := o.step_spec (input w) (stk w) i j
    simp only [Code.evalWith, Timed.bind, hc.1, hi w hw, hj w hw]
    exact ⟨hh.1, by have := hh.2; have := hc.2.2; omega⟩
  | @test Γ _ n a ha _ _ iy ino =>
    obtain ⟨i,hi⟩ := h _ ha
    obtain ⟨y,hy⟩ := iy _ (h.cut _) fun Λ s e => finish _ s ((le_cut _ _).trans e)
    obtain ⟨z,hz⟩ := ino _ (h.cut _) fun Λ s e => finish _ s ((le_cut _ _).trans e)
    refine ⟨.test i y z, fun w hw => ?_⟩
    by_cases he : a w = 0
    · have hh := hy w ⟨hw,he⟩
      simp only [Code.evalWith, Source.check_eq, Timed.bind, hi w hw, he, decide_true, ↓reduceIte]
      exact ⟨hh.1, by have := hh.2; omega⟩
    · have hh := hz w ⟨hw,he⟩
      simp only [Code.evalWith, Source.check_eq, Timed.bind, hi w hw, he, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hh.1, by have := hh.2; omega⟩
  | square hb hl => exact absurd (hb.trans_le hl) (Nat.lt_irrefl 0)
  | weaken _ hnm ih =>
    obtain ⟨k,hk⟩ := ih stk h finish
    exact ⟨k, fun w hw => ⟨(hk w hw).1, (hk w hw).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hnm) _)⟩⟩

/-- A single program works simultaneously on all live inputs. Both
the value and cost in the conclusion come from Code.exec. -/
theorem realize [DecidableEq F] (t : Plan raw Γ n P)
    (input : X → ι → F) (stk : X → ℕ → F) (h : Realized Γ input stk)
    (spec : X → Y → Prop) (finish : ∀ Λ, Γ ≤ Λ → P Λ → ∃ y, ∀ w, Λ.live w → spec w y) :
    ∃ c : Code ι Y, ∀ w, Γ.live w →
      let u := c.exec (input w) (stk w)
      spec w u.value ∧ u.cost ≤ 5*n := by
  apply realizeWith t input stk h 0 (fun y _ _ => Timed.ret y) spec
  intro Λ s e hP _
  obtain ⟨y,hy⟩ := finish _ e hP
  exact ⟨y, fun w hw => ⟨hy w hw, le_rfl⟩⟩

def initial (input : X → ι → F) : View X F := ⟨fun _ => True, fun x => ∃ i, x = fun w => input w i⟩

theorem initial_realized (input : X → ι → F) :
    Realized (initial input) input (fun _ _ => 0) :=
  realized_of (by rintro _ ⟨i,rfl⟩; exact ⟨.input i, by intros; rfl⟩)

theorem extract [DecidableEq F] {input : X → ι → F} (t : Plan raw (initial input) n P)
    (spec : X → Y → Prop) (finish : ∀ Λ, P Λ → ∃ y, ∀ w, Λ.live w → spec w y) :
    ∃ c : Code ι Y, ∀ w, spec w (c.run (input w)).value ∧ (c.run (input w)).cost ≤ 5*n := by
  obtain ⟨c,hc⟩ := t.realize input (fun _ _ => 0)
    (initial_realized input)
    spec (fun Λ _ => finish Λ)
  exact ⟨c, fun w => hc w trivial⟩

end Plan
end
end Delta
