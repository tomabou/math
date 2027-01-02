import NR53.RibbonRoot

/-! Each output stamp is a subsequence of the original postorder stamps, including after merges of equal consecutive supports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open Finset Matrix Module Skew Skew.Hubs Front Wedge Wedge.Spin Wedge.Spin.Fold Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L G : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n}
variable {xs ys zs : List (Stamp n)} {b c v : Stamp n}
open Reader
variable {S : Set (Fin n)}

section
open Branched Branched.Reduce
variable {vs ws : List (Slip F (Fin n))} {t₀ t₁ : Replace.Packet F}
  {m : ℕ} {κ : Wedge.Spin.Archive F (Fin n)}

def stamp (x : Slip F (Fin n)) : Stamp n := (x.domain,x.center)

theorem subsequence (vs : List (Slip F (Fin n))) :
    ((broad (Fold.fold vs)).map stamp).Sublist (vs.map stamp) := by
  apply List.Sublist.trans (List.filter_sublist.map _)
  induction vs with
  | nil => exact .refl _
  | cons v vs ih =>
    rw [Fold.fold]
    cases h : Fold.fold vs with
    | nil =>
      rw [h] at ih
      exact .cons_cons _ ih
    | cons y ys =>
      rw [h] at ih
      rw [Fold.insert]
      split
      · exact .cons _ ih
      exact .cons_cons _ ih

theorem same_shape (u : Read κ m vs) (v : Read κ m ws) (r : vs.length = ws.length) :
    vs.map stamp = ws.map stamp := by
  induction vs generalizing ws with
  | nil => cases ws <;> simp_all
  | cons b vs ih =>
    cases ws with
    | nil => simp at r
    | cons c ws =>
      have t := Nat.succ.inj r
      rw [Read,t] at u
      rw [Read] at v
      have e : b.domain = c.domain :=
        Set.ext (fun i => (u.1.area i).symm.trans (v.1.area i))
      have y : b.center = c.center := κ.axes.injective (Fin.ext (u.1.pin.symm.trans v.1.pin))
      simp only [List.map_cons,ih u.2 v.2 t,stamp,e,y]

theorem Ribbon.filtered [DecidableEq F] (r : Ribbon γ L (vs.map stamp)) (u : Stack n t₀ vs)
    (t : Peel.Trace n t₀ t₁) :
    ∃ ws, Stack n t₁ ws ∧ Ribbon γ L (ws.map stamp) ∧
      ∀ b ∈ ws.map stamp, ¬ Tiny b.1 := by
  obtain ⟨ys,f,g⟩ := t
  rw [same_shape u.2 f.2 (u.1.symm.trans f.1)] at r
  refine ⟨_,g,r.sub (subsequence _),?_⟩
  intro b e
  obtain ⟨x,p,rfl⟩ := List.mem_map.mp e
  have a := (List.mem_filter.mp p).2
  simpa [stamp,tiny] using a

end

/-! No siblings can intervene from outside the common ancestor. An intervening wide sibling with one of the same rows is on the ancestor chain. -/
theorem Ribbon.over (u : Ribbon γ L xs) (q : xs.head? = some b) (r : xs.getLast? = some v)
    (s : i ∈ b.1) (t : i ∈ v.1) : ∀ c ∈ xs, Bands.below γ c b.1 b.2 := by
  induction u with
  | nil => simp at q
  | @merge L G xs ys l w e a d =>
    by_cases m : xs = []
    · subst xs;simpa using d (by simpa using q) (by simpa using r)
    by_cases n : ys = []
    · subst ys;simpa using a (by simpa using q) (by simpa using r)
    rw [List.getLast?_append_of_ne_nil _ m] at r
    have h : b ∈ ys := by
      apply List.mem_of_mem_head?
      cases ys
      · contradiction
      exact q
    have k : v ∈ xs := List.mem_of_mem_getLast? r
    exact (Set.disjoint_left.mp e ((l.inside k).2.2 t) ((w.inside h).2.2 s)).elim
  | root _ _ _ y _ =>
    simp only [List.head?_cons,Option.some.injEq] at q
    subst b
    intro c h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨Set.Subset.rfl,fun _ _ => .inl rfl⟩
    exact y c h

theorem Ribbon.pair (u : Ribbon γ L xs) (p : [b,c].Sublist xs) (s : i ∈ b.1) (t : i ∈ c.1) :
    Bands.below γ c b.1 b.2 :=
  (u.sub p).over rfl rfl s t c (by simp)

theorem Ribbon.spine (u : Ribbon γ L xs) (p : [b,c,v].Sublist xs) (s : i ∈ b.1) (t : i ∈ v.1) :
    Bands.below γ c b.1 b.2 :=
  (u.sub p).over rfl rfl s t c (by simp)

theorem wide_of_shape (p : j ∈ L) (t : ¬Tiny L) : IndexStack.wide j L := by
  by_contra e
  apply t
  by_cases g : ∃ i ∈ L, i ≠ j
  · obtain ⟨i,b,m⟩ := g
    refine ⟨j,i,Set.Subset.antisymm ?_ (by rintro _ (rfl|rfl);exact p;exact b)⟩
    intro k y
    by_cases z : k = j
    · simp [z]
    exact .inr (show k = i from Classical.byContradiction fun d => e ⟨k,i,y,b,z,m,d⟩)
  refine ⟨j,j,Set.Subset.antisymm ?_ (by simp [p])⟩
  exact fun k y => .inl (Classical.byContradiction fun d => g ⟨k,y,d⟩)

theorem has_row (p : j ∈ L) (g : Phys.binary γ L) (d : IndexStack.wide j L) :
    ∃ i, i ∈ L ∧ γ i = true := by
  obtain ⟨b,c,y,z,a,f,v⟩ := d
  by_contra! e
  obtain ⟨u,w,l⟩ := g (fun i h => Bool.eq_false_iff.mpr (e i h))
  have := l b y
  have := l c z
  have := l j p
  grind

end NR53.Phys.Bands
