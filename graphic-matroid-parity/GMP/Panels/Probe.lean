import GMP.Panels.Cert

/-!
# Deterministic comparison at a single rectangle

An attempt asks for a nonzero of either column, a nonzero of their sum,
and at most two more nonzeros avoiding one color. Correctness is uniform
over every implementation of these searches, including the reference
ordered search. A recursive query is only issued on pending rows with
different colors.
-/

namespace GMP.Panels

open UMP.Root

variable {R J K X : Type}

/-- The column, an optional forbidden color and the resulting row. -/
abbrev Search (R : Type) := (R → Bit) → Option R → Option R

def Eligible (s : Front R) (c : R → Bit) (ban : Option R) (x : R) : Prop :=
  s.keep x = true ∧ c x ≠ 0 ∧ ban ≠ some (s.tint x)

instance [DecidableEq R] (s : Front R) (c : R → Bit) (ban : Option R) (x : R) :
    Decidable (Eligible s c ban x) := by
  unfold Eligible
  infer_instance

structure SearchLaw (s : Front R) (find : Search R) : Prop where
  found : ∀ c ban x, find c ban = some x → Eligible s c ban x
  absent : ∀ c ban, find c ban = none → ∀ x, ¬ Eligible s c ban x

/-- A concrete deterministic implementation, charging only the abstract searches here. -/
def ordered [DecidableEq R] (xs : List R) (s : Front R) : Search R :=
  fun c ban => xs.find? fun x => decide (Eligible s c ban x)

theorem ordered_law [DecidableEq R] (xs : List R) (covers : ∀ i, i ∈ xs)
    (s : Front R) : SearchLaw s (ordered xs s) := by
  constructor
  · intro c ban x h
    unfold ordered at h
    simpa only [decide_eq_true_eq] using List.find?_some h
  · intro c ban h x hx
    exact List.find?_eq_none.mp h x (covers _) (decide_eq_true hx)

variable {s : Front R} {find : Search R} {c d : R → Bit} {a b z D : R}

theorem SearchLaw.empty (h : SearchLaw s find) (miss : find c none = none) :
    s.Empty c := by
  intro x hx
  by_contra nz
  exact h.absent _ _ miss x ⟨hx,nz,by simp⟩

theorem SearchLaw.support (h : SearchLaw s find) (miss : find c (some D) = none) :
    s.On c D := by
  intro x hx nx
  by_contra ne
  exact h.absent _ _ miss x ⟨hx,nx,by simpa using Ne.symm ne⟩

/-- Each of the first four alternatives settles a failed comparison. -/
inductive Event (R : Type) where
  | eraseLeft
  | eraseRight
  | equal
  | mono (color : R)
  | down (e f : R)
  deriving DecidableEq

def Correct (s : Front R) (c d : R → Bit) : Event R → Prop
  | .eraseLeft => s.Empty c
  | .eraseRight => s.Empty d
  | .equal => s.Hit c ∧ s.Hit d ∧ s.Agree c d
  | .mono C => s.Hit c ∧ s.Hit d ∧ s.On c C ∧ s.On d C
  | .down e f => s.Request e f ∧ Cross c d e f

/-- A nonzero row is independent of at least one of two independent rows. -/
def chooseOutside (c d : R → Bit) (a b z : R) : Event R :=
  if Cross c d a z then .down a z else .down b z

private theorem outside_good (ha : s.keep a = true) (hb : s.keep b = true)
    (hz : s.keep z = true) (hab : s.tint a = s.tint b)
    (hz' : s.tint a ≠ s.tint z) (ab : Cross c d a b) (nz : Incident c d z) :
    Correct s c d (chooseOutside c d a b z) := by
  unfold chooseOutside
  split
  · rename_i h
    exact ⟨⟨ha,hz,hz'⟩,h⟩
  · rename_i h
    refine ⟨⟨hb,hz,by rwa [← hab]⟩,?_⟩
    exact of_not_not fun h' => tied_rows nz h (fun h'' => h' h''.flip) ab

/-- Once two independent rows exist, only a one-color obstruction remains. -/
def finish [DecidableEq R] (s : Front R) (find : Search R) (c d : R → Bit)
    (a b : R) : Event R :=
  if s.tint a ≠ s.tint b then .down a b else
    match find c (some (s.tint a)) with
    | some z => chooseOutside c d a b z
    | none =>
      match find d (some (s.tint a)) with
      | some z => chooseOutside c d a b z
      | none => .mono (s.tint a)

private theorem finish_correct [DecidableEq R] (law : SearchLaw s find)
    (hc : s.Hit c) (hd : s.Hit d) (ha : s.keep a = true) (hb : s.keep b = true)
    (ab : Cross c d a b) : Correct s c d (finish s find c d a b) := by
  unfold finish
  split
  · rename_i ne
    exact ⟨⟨ha,hb,ne⟩,ab⟩
  · rename_i eq
    have same := not_not.mp eq
    cases h₁ : find c (some (s.tint a)) with
    | some z =>
      obtain ⟨hz,nz,hban⟩ := law.found _ _ _ h₁
      exact outside_good ha hb hz same (fun e => hban (congrArg some e)) ab (.inl nz)
    | none =>
      cases h₂ : find d (some (s.tint a)) with
      | some z =>
        obtain ⟨hz,nz,hban⟩ := law.found _ _ _ h₂
        exact outside_good ha hb hz same (fun e => hban (congrArg some e)) ab (.inr nz)
      | none => exact ⟨hc,hd,law.support h₁,law.support h₂⟩

/-- One attempt. All searches are explicit and may use different tie-breaking orders. -/
def attempt [DecidableEq R] (s : Front R) (find : Search R) (c d : R → Bit) : Event R :=
  match find c none with
  | none => .eraseLeft
  | some a =>
    match find d none with
    | none => .eraseRight
    | some b =>
      match find (c+d) none with
      | none => .equal
      | some z =>
        if d a = 0 then finish s find c d a b else finish s find c d a z

private theorem binary_equal : ∀ x y : Bit, x + y = 0 → x = y := by decide

private theorem binary_cross : ∀ x y a b : Bit, x ≠ 0 → y ≠ 0 → a + b ≠ 0 →
    x * b ≠ a * y := by decide

theorem attempt_correct [DecidableEq R] (law : SearchLaw s find) (c d : R → Bit) :
    Correct s c d (attempt s find c d) := by
  unfold attempt
  cases h₁ : find c none with
  | none => exact law.empty h₁
  | some a =>
    obtain ⟨ha,na,_⟩ := law.found _ _ _ h₁
    have hc : s.Hit c := ⟨a,ha,na⟩
    cases h₂ : find d none with
    | none => exact law.empty h₂
    | some b =>
      obtain ⟨hb,nb,_⟩ := law.found _ _ _ h₂
      have hd : s.Hit d := ⟨b,hb,nb⟩
      cases h₃ : find (c+d) none with
      | none => exact ⟨hc,hd,fun x hx => binary_equal _ _ (law.empty h₃ x hx)⟩
      | some z =>
        obtain ⟨hz,nz,_⟩ := law.found _ _ _ h₃
        simp only
        split
        · rename_i e
          apply finish_correct law hc hd ha hb
          unfold Cross
          rw [e,mul_zero]
          exact mul_ne_zero na nb
        · rename_i ne
          exact finish_correct law hc hd ha hz (binary_cross _ _ _ _ na ne nz)

/-- The local action on the upper registry. A descent itself does not change it. -/
def Event.act [DecidableEq J] (u : Front J) (i j : J) : Event R → Front J
  | .eraseLeft => u.erase i
  | .eraseRight => u.erase j
  | .equal | .mono _ => u.join i j
  | .down _ _ => u

def Event.miss : Event R → Prop
  | .down _ _ => False
  | _ => True

section Apply

variable [Fintype R] [DecidableEq J] [Field K] {v : R → X → K}
    {σ : Bit →+* K} {A : Table R J} {u : Front J} {i j : J} {e : Event R}

theorem Correct.update (h : Correct s (A i) (A j) e)
    (good : Good σ v A s u) (req : u.Request i j) :
    Good σ v A s (e.act u i j) := by
  cases e with
  | eraseLeft => exact good.delete h
  | eraseRight => exact good.delete h
  | equal =>
    obtain ⟨ni,nj,eq⟩ := h
    exact ⟨good.lower,good.live,good.cert.join_equal req.1 req.2.1 ni nj eq⟩
  | mono D =>
    obtain ⟨ni,nj,si,sj⟩ := h
    exact ⟨good.lower,good.live,good.cert.join_support req.1 req.2.1 ni nj si sj⟩
  | down _ _ => exact good

omit [Fintype R] in
theorem Event.refines (e : Event R) (u : Front J) (i j : J) :
    u.Refines (e.act u i j) := by
  cases e with
  | eraseLeft => exact u.refines_erase i
  | eraseRight => exact u.refines_erase j
  | equal | mono _ => exact u.refines_join i j
  | down _ _ => exact .refl _

omit [Fintype R] in
theorem Event.reject (miss : e.miss) (u : Front J) (i j : J) :
    ¬ (e.act u i j).Request i j := by
  cases e with
  | eraseLeft => simp [Event.act,Front.Request,Front.erase]
  | eraseRight => simp [Event.act,Front.Request,Front.erase]
  | equal | mono _ => simp [Event.act,Front.Request,Front.join,merge]
  | down _ _ => contradiction

omit [Fintype R] in
theorem Event.drop [Fintype J] (miss : e.miss) (req : u.Request i j) :
    (e.act u i j).mass < u.mass := by
  cases e with
  | eraseLeft => exact u.mass_erase i req.1
  | eraseRight => exact u.mass_erase j req.2.1
  | equal | mono _ => exact u.mass_join i j req.2.2
  | down _ _ => contradiction

theorem Correct.fail (h : Correct s (A i) (A j) e)
    (good : Good σ v A s u) (req : u.Request i j) (miss : e.miss) :
    ¬ Independent (next σ v A i) (next σ v A j) :=
  fun ind => Event.reject miss u i j ((h.update good req).upper.request ind)

end Apply

end GMP.Panels
