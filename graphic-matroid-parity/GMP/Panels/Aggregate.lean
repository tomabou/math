import GMP.Panels.Geometry

/-!
# The support of a sum of contracted terms

A list of original coordinates describes the corresponding binary vector.
The coefficient of a given slot may already include a sum over many
matchings. The proof is insensitive to duplicates and cancellations.
-/

namespace GMP.Panels.Geometry

open UMP.Shell.Fold

variable {A : Type} {D f : ℕ}

/-- Keep the distinction between a two-coordinate child and two direct
positions until after the coefficient of the whole child has been taken. -/
def ports (f : ℕ) (g : Gate D A) : List (List A) :=
  (if g.u = f then [g.low] else []) ++ (if D - g.t = f then [g.high] else [])

def Frame.portsAt (F : Frame D A) : List (List A) :=
  (if F.start = F.height then [F.first] else []) ++ F.gates.flatMap (ports F.height)

theorem Frame.flatten (F : Frame D A) : F.portsAt.flatten = F.candidates := by
  have each : (fun g : Gate D A => (ports F.height g).flatten) = Gate.terminals F.height := by
    funext g
    unfold ports Gate.terminals
    split_ifs <;> simp
  have step : ∀ xs : List (Gate D A), (xs.flatMap (ports F.height)).flatten =
      xs.flatMap (Gate.terminals F.height) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.flatten_append,ih,congrFun each g]
  unfold portsAt candidates
  rw [List.flatten_append,step]
  split_ifs <;> simp

theorem Frame.gate_mem (F : Frame D A) {g : Gate D A} (hg : g ∈ F.gates)
    (eq : g.u = F.height) : g.low ∈ F.portsAt :=
  List.mem_append_right _
    (List.mem_flatMap.mpr ⟨g,hg,by simp [ports,eq]⟩)

theorem Frame.first_mem (F : Frame D A) (eq : F.start = F.height) : F.first ∈ F.portsAt :=
  List.mem_append_left _ (by simp [eq])

private theorem only {xs : List (List A)} {l : List A} (mem : l ∈ xs)
    (eq : xs.flatten = l) : ∀ y ∈ xs, y = [] ∨ y = l := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem mem
  have len := congrArg List.length eq
  rw [List.flatten_append,List.flatten_cons,List.length_append,List.length_append] at len
  have hu : u.flatten = [] := List.length_eq_zero_iff.mp (by omega)
  have hv : v.flatten = [] := List.length_eq_zero_iff.mp (by omega)
  intro y hy
  rw [List.mem_append,List.mem_cons] at hy
  rcases hy with hu' | rfl | hv'
  · exact Or.inl (List.flatten_eq_nil_iff.mp hu y hu')
  · exact Or.inr rfl
  · exact Or.inl (List.flatten_eq_nil_iff.mp hv y hv')

variable [DecidableEq A]

/-- The exact binary vector of a set of coordinates. -/
def named (xs : List A) : A → Bit := fun a => if a ∈ xs then 1 else 0

@[simp] theorem named_nil : named ([] : List A) = 0 := by
  ext
  simp [named]

theorem named_of_support {v : A → Bit} {xs : List A}
    (h : ∀ a, v a ≠ 0 → a ∈ xs) :
    ∃ ys : List A, ys.length ≤ xs.length ∧ v = named ys := by
  refine ⟨xs.filter (fun a => decide (v a ≠ 0)),List.length_filter_le _ _,?_⟩
  funext a
  by_cases hz : v a = 0
  · simp [named,hz]
  · have bit : ∀ b : Bit, b ≠ 0 → b = 1 := by decide
    simpa [named,h a hz,hz] using bit (v a) hz

/-- A direct expansion, without choosing a global order of the matchings. -/
def mix (xs : List (Bit × List A)) : A → Bit :=
  (xs.map fun t => t.1 • named t.2).sum

def Frame.Expansion (F : Frame D A) (v : A → Bit) : Prop :=
  ∃ xs : List (Bit × List A), (∀ t ∈ xs, t.2 ∈ F.portsAt) ∧ v = mix xs

namespace Frame

variable {F : Frame D A} {v : A → Bit}

theorem Expansion.support (h : F.Expansion v) (a : A) (ha : v a ≠ 0) :
    a ∈ F.candidates := by
  rw [← F.flatten]
  obtain ⟨xs,hxs,rfl⟩ := h
  by_contra hn
  apply ha
  clear ha
  induction xs with
  | nil => simp [mix]
  | cons t xs ih =>
    have ht : a ∉ t.2 := fun mem => hn (List.mem_flatten.mpr ⟨_,hxs t List.mem_cons_self,mem⟩)
    specialize ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    change (t.1 • named t.2 + mix xs) a = 0
    simp [ih,named,ht]

/-- An actual binary vector on the original coordinates with at most two ones. -/
theorem Expansion.two (h : F.Expansion v) : ∃ xs : List A, xs.length ≤ 2 ∧ v = named xs := by
  obtain ⟨ys,b,he⟩ := named_of_support h.support
  exact ⟨ys,b.trans F.two,he⟩

theorem Expansion.card [Fintype A] (h : F.Expansion v) :
    (Finset.univ.filter (fun a => v a ≠ 0)).card ≤ 2 := by
  have incl : Finset.univ.filter (fun a => v a ≠ 0) ⊆ F.candidates.toFinset := by
    intro a ha
    exact List.mem_toFinset.mpr (h.support a (Finset.mem_filter.mp ha).2)
  exact (Finset.card_le_card incl).trans (F.candidates.toFinset_card_le.trans F.two)

private theorem Expansion.scalar (h : F.Expansion v) {l : List A}
    (hl : l ∈ F.portsAt) (eq : F.candidates = l) : ∃ c : Bit, v = c • named l := by
  have ho := only hl (F.flatten.trans eq)
  obtain ⟨xs,hxs,rfl⟩ := h
  induction xs with
  | nil => exact ⟨0,by simp [mix]⟩
  | cons t xs ih =>
    obtain ⟨c,hc⟩ := ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    change ∃ d : Bit, t.1 • named t.2 + mix xs = d • named l
    rw [hc]
    rcases ho t.2 (hxs t List.mem_cons_self) with he | he
    · exact ⟨c,by simp [he]⟩
    · exact ⟨t.1 + c,by rw [he,add_smul]⟩

/-- The equality case for a moved child is stronger than a bound on the
support. The entire vector is a scalar multiple of the child's vector. -/
theorem Expansion.child (h : F.Expansion v) {g : Gate D A} (hg : g ∈ F.gates)
    (early : g.t + g.u < D) (eq : g.u = F.height) :
    ∃ c : Bit, v = c • named g.low :=
  h.scalar (F.gate_mem hg eq) (F.child_only hg early eq)

theorem Expansion.inherited (h : F.Expansion v) (eq : F.start = F.height) :
    ∃ c : Bit, v = c • named F.first :=
  h.scalar (F.first_mem eq) (F.inherited_only eq)

end Frame

end GMP.Panels.Geometry
