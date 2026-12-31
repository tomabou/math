import NR53.FanCost

/-! A costed range tree for P.19. Values V are semantic leaf data. The machine stores only summaries H and deferred operations E, using ordinary scalar and single-cell operations supplied by the implementation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Seg
variable {F X V H E : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j a r s t w c l d : ℕ}

section

abbrev File (H E : Type) := Mem (H × E)

structure Laws (V H E : Type) where
  unit : E
  act : E → V → V
  chain : E → E → E
  apply : E → H → H
  join : H → H → H
  holds : Set V → H → Prop
  seed : V
  empty : H
  neutral : ∀ x, act unit x = x
  compose : ∀ e g x, act (chain e g) x = act e (act g x)
  onMap : ∀ {S h}, holds S h → ∀ e, holds (act e '' S) (apply e h)
  onUnion : ∀ {S T h k}, holds S h → holds T k → holds (S ∪ T) (join h k)
  base : holds {seed} empty

structure Machine (F : Type) [Field F] [DecidableEq F] (C : Laws V H E) : Prop where
  unit : ∀ {X : Type}, Fixed F (fun _ : X => C.unit)
  chain : Fixed F (fun t : E × E => C.chain t.1 t.2)
  apply : Fixed F (fun t : E × H => C.apply t.1 t.2)
  join : Fixed F (fun t : H × H => C.join t.1 t.2)
  empty : ∀ {X : Type}, Fixed F (fun _ : X => C.empty)

def region (a d : ℕ) := Set.Ico a (a+2^d)
def span (p d : ℕ) := Set.Ico p (p+2*2^d-1)
def values (a d : ℕ) (f : Mem V) : Set V := f '' region a d

def Packed (C : Laws V H E) : ℕ → ℕ → ℕ → File H E → Mem V → Prop
  | 0,p,a,z,f => C.holds (values a 0 f) (z p).1
  | d+1,p,a,z,f =>
    C.holds (values a (d+1) f) (z p).1 ∧
    ∃ g : Mem V, (∀ i ∈ region a (d+1), f i = C.act (z p).2 (g i)) ∧
      Packed C d (p+1) a z g ∧ Packed C d (p+2*2^d) (a+2^d) z g

variable {C : Laws V H E} {z : File H E} {f g : Mem V}

theorem Packed.root (v : Packed C d p a z f) : C.holds (values a d f) (z p).1 := by
  cases d
  · exact v
  · exact v.1

theorem mem_region : i ∈ region a d ↔ a ≤ i ∧ i < a+2^d := Iff.rfl
theorem mem_span : i ∈ span p d ↔ p ≤ i ∧ i < p+2*2^d-1 := Iff.rfl

theorem split : region a (d+1) = region a d ∪ region (a+2^d) d := by
  ext i;rw [Set.mem_union,mem_region,mem_region,mem_region,pow_succ];omega

theorem top : p ∈ span p d := by
  have : 0 < 2^d := by positivity
  rw [mem_span];omega

theorem values_eq (e : ∀ i ∈ region a d, f i = g i) : values a d f = values a d g :=
  Set.EqOn.image_eq e

theorem Packed.congr (v : Packed C d p a z f) (e : ∀ i ∈ region a d, f i = g i) :
    Packed C d p a z g := by
  have m := values_eq e
  cases d with
  | zero => rw [Packed,← m];exact v
  | succ d =>
    obtain ⟨l,u,h,y,b⟩ := v
    exact ⟨m ▸ l,u,fun i r => (e i r).symm.trans (h i r),y,b⟩

end

/-! Preorder storage. A subtree of width 2^d occupies 2^(d+1)-1 records. The sibling ranges do not overlap and omit the parent cell. -/
section
variable {C : Laws V H E} {z y b : File H E} {f g : Mem V} {u v : E}

theorem left : span (p+1) d ⊆ span p (d+1) := by
  intro i;rw [mem_span,mem_span,pow_succ];omega

theorem right : span (p+2*2^d) d ⊆ span p (d+1) := by
  intro i
  have : 0 < 2^d := by positivity
  rw [mem_span,mem_span,pow_succ];omega

theorem separate (e : i ∈ span (p+1) d) (v : i ∈ span (p+2*2^d) d) : False := by
  rw [mem_span] at e v;omega

theorem not_left : p ∉ span (p+1) d := by simp [span]

theorem not_right : p ∉ span (p+2*2^d) d := by
  have : 0 < 2^d := by positivity
  rw [mem_span];omega

def Stable (p d : ℕ) (z y : File H E) := ∀ i, i ∉ span p d → y i = z i

theorem Stable.refl : Stable p d z z := fun _ _ => rfl

theorem Stable.trans (v : Stable p d z y) (l : Stable p d y b) :
    Stable p d z b := fun i a => (l i a).trans (v i a)

theorem Stable.grow (v : Stable p d z y) (a : span p d ⊆ span k t) :
    Stable k t z y := fun i e => v i (fun r => e (a r))

theorem Stable.write (u : H × E) : Stable p d z (store z p u) := by
  intro i e
  exact store_other _ _ (by rintro rfl;exact e top)

theorem Packed.elsewhere (h : Packed C d p a z f) (e : ∀ i ∈ span p d, z i = y i) :
    Packed C d p a y f := by
  induction d generalizing a p f with
  | zero => rw [Packed,← e _ top];exact h
  | succ d ih =>
    obtain ⟨u,g,v,l,r⟩ := h
    rw [Packed,← e _ top]
    exact ⟨u,g,v,ih l (fun i g => e i (left g)),ih r (fun i g => e i (right g))⟩

theorem Packed.other_left (h : Packed C d (p+2*2^d) a z f) (e : Stable (p+1) d z y) :
    Packed C d (p+2*2^d) a y f :=
  h.elsewhere (fun i v => (e i (fun g => separate g v)).symm)

theorem Packed.other_right (h : Packed C d (p+1) a z f) (e : Stable (p+2*2^d) d z y) :
    Packed C d (p+1) a y f :=
  h.elsewhere (fun i v => (e i (separate v)).symm)

theorem Packed.write_parent (h : Packed C d i a z f) (e : p ∉ span i d) (v : H × E) :
    Packed C d i a (store z p v) f :=
  h.elsewhere (fun j u => (store_other _ _ (show j ≠ p by rintro rfl;contradiction)).symm)

end

end NR53.Seg
