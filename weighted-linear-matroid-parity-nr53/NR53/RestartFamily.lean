import NR53.RestartPlan

/-! A surviving unit and its auxiliary partner occupy a two-element leaf. The actual heights, fees and top form on that leaf follow from absence of writes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {a : ↥S} {x : Refill.File F}
  {C B : Matrix (Fin n) (Fin n) F} {H D₀ : Form F (Fin n → F)}
  {f g : Fin n → Fin n} {π s q t : Fin n → ℤ}
  {P₀ Q₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
  {G R₀ : Fin n → FamilyOut F (Fin n)}
  {l : Ordinary.Answer} {v : Addr}

namespace Design
variable (u : Design τ x α q P₀ A₀ H)

include u

theorem outer (a : ↥S) :
    Branch x (topForm H A₀) (Recording.label τ) (leafFees n x.table) q x.count A₀
      (gate τ a) {gate τ a,Units τ a}
      (leaf F q (tones n x.rows) (gate τ a) {gate τ a,Units τ a}) := by
  let X : Set (Fin n) := {gate τ a,Units τ a}
  have y : gate τ a ∈ X := .inl rfl
  have b : Units τ a ∈ X := .inr rfl
  have go (i) (m : i ∈ X) : i ∉ realm τ := by
    rcases (show i = gate τ a ∨ i = Units τ a from m) with rfl|rfl
    · exact gate_out _ _
    · exact unit_out _ _
  have loc (i) : i ∈ X ↔ Recording.label τ i = gate τ a :=
    (or_comm.trans (gate_part τ a i).symm)
  have h (i) (m : i ∈ X) := u.external_pile (go i m)
  refine ⟨?_,?_,?_,.flat y ⟨_,b,gate_pair τ a⟩ (fun _ e => by rw [h _ e]; rfl) rfl,
    .leaf y (fun i => by rw [gate_label]; exact loc i) (fun _ e => by rw [h _ e]; rfl) ?_ ?_,
    .leaf (fun _ => ⟨gate τ a,Units τ a,fun _ e => e⟩) (fun _ e => by rw [h _ e]; rfl)⟩
  · intro i e
    exact (loc i).mp e ▸ u.external_price (go _ e)
  · intro i e
    rw [h _ e]
    have d : TrueDepth (blankPile F) := ⟨Iff.rfl,fun _ w => (Nat.not_lt_zero _ w).elim⟩
    exact ⟨d,by rw [original_base d rfl]; exact (u.outside _ (go _ e)).symm⟩
  · intro i e
    rcases (show i = gate τ a ∨ i = Units τ a from e) with rfl|rfl
    · rfl
    rw [u.evenUnit,u.quiet _ ⟨_,rfl⟩]
    rfl
  · exact fun _ e _ k => u.top_blank a (Or.symm e) (Or.symm k)
  · intro i e
    exact u.built.confined.axis (by rw [u.area];exact go i e)

theorem end_cross (z : ¬α.together i k) :
    topForm H A₀ i k = Spin.mat A₀ (axis F i) ⬝ᵥ Spin.physical H *ᵥ Spin.mat A₀ (axis F k) := by
  by_cases a : i ∈ realm τ
  · by_cases b : k ∈ realm τ
    · rw [← u.area] at a b
      exact cross_read u.built a b z H
    change (Spin.forestForm H A₀).val (axis F i) (axis F k) = _
    rw [Form.skew,Spin.physical,(H.table_alt (axis F)).skew]
    exact congrArg Neg.neg (u.free b i)
  exact u.free a k

end Design

/-! Cover all indices by actual fibers. Universal quantification over outputs for the original pairs is retained separately from auxiliary leaves. -/

def present (τ : Reprice.Task (Ordinary.Name p S) n) (f : Fin n → Fin n) :=
  {j | f j = j ∧ ¬dummyRow τ j}

structure Global (τ : Reprice.Task (Ordinary.Name p S) n) (x : Refill.File F)
    (α : Spin.Structure (Fin n)) (q : Fin n → ℤ) (P₀ : FamilyOut F (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (H : Form F (Fin n → F))
    (f : Fin n → Fin n) (G : Fin n → FamilyOut F (Fin n)) : Prop
    extends Design τ x α q P₀ A₀ H where
  fixed : ∀ i, f (f i) = f i
  here : ∀ i, i ∈ realm τ ↔ f i ∈ realm τ
  group : ∀ i k, α.together i k → f i = f k
  together : ∀ i ∈ realm τ, ∀ k ∈ realm τ, f i = f k → α.together i k
  part : ∀ k, f k = k → Branch x (topForm H A₀) (Recording.label τ) (leafFees n x.table)
    q x.count A₀ k (Reader.part f k) (G k)
  raw : Spin.Parallel P₀ (Join G (present τ f))

theorem Design.full (u : Design τ x α q P₀ A₀ H) : ∃ f G, Global τ x α q P₀ A₀ H f G := by
  obtain ⟨g,T,b⟩ := u.tops
  let f := paste (realm τ) g (Recording.label τ)
  let V := fun j => leaf F q (tones n x.rows) j (Reader.part f j)
  let G := paste (realm τ) T V
  have yes (i) (a : i ∈ realm τ) : f i = g i := paste_left a
  have no (i) (a : i ∉ realm τ) : f i = Recording.label τ i := ite_eq_right a
  have fixed (i) : f (f i) = f i := by
    by_cases a : i ∈ realm τ
    · have h := b.split.inside i (u.area.symm ▸ a)
      rw [yes i a,yes _ (u.area ▸ h.1),h.2]
    obtain ⟨k,rfl|rfl⟩ := external a
    · rw [no _ a,unit_label,no _ (gate_out _ _),gate_label]
    rw [no _ a,gate_label,no _ a,gate_label]
  have atHome (i) : i ∈ realm τ ↔ f i ∈ realm τ := by
    by_cases a : i ∈ realm τ
    · rw [yes _ a]
      exact iff_of_true a (u.area ▸ (b.split.inside _ (u.area.symm ▸ a)).1)
    rw [no _ a]
    obtain ⟨k,rfl|rfl⟩ := external a
    · rw [unit_label];exact iff_of_false a (gate_out _ _)
    rw [gate_label]
  have pair (k) (a : k ∉ realm τ) (h : f k = k) : ∃ t, k = gate τ t := by
    rw [no _ a] at h
    obtain ⟨t,rfl|rfl⟩ := external a
    · exact ⟨_,h.symm.trans (unit_label _ _)⟩
    exact ⟨_,rfl⟩
  have tags : present τ f = centers g α.zone := by
    ext k
    constructor
    · rintro ⟨w,h⟩
      have z : k ∈ realm τ := by
        by_contra e
        exact h (pair k e w)
      exact ⟨u.area.symm ▸ z,(yes _ z).symm.trans w⟩
    intro h
    have z : k ∈ realm τ := u.area ▸ h.1
    exact ⟨(yes _ z).trans h.2,real_active τ z⟩
  refine ⟨f,G,u,fixed,atHome,?_,?_,?_,?_⟩
  · intro i k h
    obtain ⟨a,d⟩ := Spin.Structure.member h
    rw [yes _ (u.area ▸ a),yes _ (u.area ▸ d)]
    exact (b.split.same _ a _ d).mpr h
  · intro i a k d
    rw [yes _ a,yes _ d]
    exact (b.split.same _ (u.area.symm ▸ a) _ (u.area.symm ▸ d)).mp
  · intro k h
    by_cases a : k ∈ realm τ
    · have m : k ∈ centers g α.zone := ⟨u.area.symm ▸ a,(yes _ a).symm.trans h⟩
      have t : Reader.part f k = Reader.part g k := by
        ext i
        constructor
        · intro y
          have e := (atHome i).mpr ((show f i = k from y).symm ▸ a)
          exact (yes _ e).symm.trans y
        intro y
        exact (yes _ (u.area ▸ b.split.closed m y)).trans y
      rw [t,show G k = T k from paste_left a]
      exact b.part _ m
    obtain ⟨j,rfl⟩ := pair k a h
    have t : Reader.part f (gate τ j) = {gate τ j,Units τ j} := by
      ext i
      change f i = gate τ j ↔ i = gate τ j ∨ i = Units τ j
      by_cases e : i ∈ realm τ
      · exact iff_of_false (fun z => a (z ▸ (atHome i).mp e))
          (by rintro (rfl|rfl);exact a e;exact unit_out _ _ e)
      rw [no _ e,gate_part,or_comm]
    rw [show G (gate τ j) = V (gate τ j) from ite_eq_right a]
    dsimp only [V]
    rw [t]
    exact u.outer j
  · rw [tags,replaceJoin (G:=G) (T:=T) (fun _ e => paste_left (u.area ▸ e.1))]
    exact b.raw

/-! Reconstruction of the original form and prices, including crossings with the auxiliary coordinates. -/
namespace Global
variable (z : Global τ x α q P₀ A₀ H f G)

include z

theorem live (i) : Live x n x.count i (f i) (q i) :=
  (z.part _ (z.fixed _)).live i rfl

theorem past (i) : TrueDepth (x.pile n x.count i) ∧
    leafFees n x.table i = originalPrice i (f i) (q i) (x.pile n x.count i) :=
  (z.part _ (z.fixed _)).past i rfl

theorem trace : View (topForm H A₀) (Recording.label τ) (x.pile n x.count)
    f (Spin.physical H) (fun i => Spin.mat A₀ (axis F i)) :=
  ⟨z.fixed,fun _ e => (z.part _ e).tree,
    fun _ _ d => z.end_cross (fun m => d (z.group _ _ m))⟩

theorem ext_pin (e : i ∉ realm τ) : f i = Recording.label τ i :=
  (z.live i).pin.symm.trans (z.external_price e).pin

theorem gate_pin (a) : f (gate τ a) = gate τ a :=
  (z.ext_pin (gate_out _ _)).trans (gate_label _ _)

theorem gate_eq (a) (i) : f i = gate τ a ↔ i = Units τ a ∨ i = gate τ a := by
  constructor
  · intro h
    have e : i ∉ realm τ := fun d => gate_out τ a (h ▸ (z.here i).mp d)
    exact (gate_part _ _ _).mp ((z.ext_pin e).symm.trans h)
  rintro (rfl|rfl)
  · exact (z.ext_pin (unit_out _ _)).trans (unit_label _ _)
  · exact z.gate_pin _

theorem gate_outside (e : i ∉ realm τ) : dummyRow τ (f i) := by
  obtain ⟨a,g⟩ := external e
  exact ⟨_,(z.gate_eq a i).mpr g⟩

theorem active_iff (i) : i ∈ realm τ ↔ ¬dummyRow τ (f i) :=
  ⟨fun d => real_active τ ((z.here i).mp d),fun t => Classical.byContradiction (fun e => t (z.gate_outside e))⟩

theorem same (d : f i = f k) : Spin.physical H i k = 0 := by
  by_cases a : i ∈ realm τ
  · exact z.blank _ _ (z.together _ a _ ((z.here k).mpr (d ▸ (z.here i).mp a)) d)
  obtain ⟨b,c⟩ := z.gate_outside a
  have e := (z.gate_eq b i).mp c
  have v := (z.gate_eq b k).mp (d.symm.trans c)
  have y (a) (j : Fin n) : Spin.physical H (gate τ a) j = 0 := z.silent _ ⟨a,rfl⟩ j
  rcases e with rfl|rfl <;> rcases v with rfl|rfl
  · exact H.alt _
  · change H.val (axis F _) (axis F _) = _
    rw [Form.skew]
    exact (congrArg Neg.neg (y _ _)).trans neg_zero
  · exact y _ _
  · exact y _ _

theorem gate_leaf (a) :
    G (gate τ a) = leaf F q (tones n x.rows) (gate τ a) (Reader.part f (gate τ a)) := by
  have m := (z.part _ (z.gate_pin a)).shelf
  have e : (x.pile n x.count (gate τ a)).1 = 0 := by rw [z.external_pile (gate_out _ _)];rfl
  cases m with
  | flat _ _ _ g => exact g
  | high b _ pos l =>
    have h := l _ b
    omega

end Global

/-! The representative map supplies one hub per part and one distinct tip per free axis. The matrix and all input coordinates are decoded from the root frame. -/
section

abbrev Main (f : Fin n → Fin n) := {i // f i = i}
abbrev Tips (f : Fin n → Fin n) := {i // f i ≠ i}

def family (τ : Reprice.Task (Ordinary.Name p S) n)
    (H : Form F (Fin n → F)) (f : Fin n → Fin n) : Family F (Fin n) (Tips f) where
  B := Spin.physical H
  c i := if dummyRow τ i then 1 else 0
  J i := biv (axis F i.val) (axis F (f i.val))
  form := H.table_alt _
  dir _ := ⟨_,_,rfl⟩

def outputs (f : Fin n → Fin n) (G : Fin n → FamilyOut F (Fin n)) (j : Main f) := G j.val

namespace Global
variable (z : Global τ x α q P₀ A₀ H f G)

def hubs (z : Global τ x α q P₀ A₀ H f G) : Hubs (family τ H f) (Main f) where
  ofAxis i := ⟨f i,z.fixed _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : f i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨k,g,h⟩ := (z.part _ i.property).shelf.other
    exact ⟨⟨k,fun a => h (a.symm.trans g)⟩,Subtype.ext g⟩
  direction _ := rfl

include z

theorem hub_part (k : Main f) :
    {i | z.hubs.ofAxis i = k} = Reader.part f k.val := by
  ext i
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem loaded :
    Loaded z.hubs (tones n x.rows) q (x.pile n x.count) (outputs f G) := by
  intro k
  rw [z.hub_part k]
  exact (z.part _ k.property).shelf

omit z in
theorem sources (τ : Reprice.Task (Ordinary.Name p S) n) (H : Form F (Fin n → F)) (f) :
    AllGates (family τ H f) (dummyRow τ) ↔ IsolatedRows (Spin.physical H) (dummyRow τ) :=
  ⟨fun h => h.silent,fun h => ⟨h,fun _ v => ite_eq_left v,fun _ v => ite_eq_right v⟩⟩

theorem gates : AllGates (family τ H f) (dummyRow τ) := (sources τ H f).mpr z.silent

theorem auxiliary : Auxiliary z.hubs (outputs f G) (dummyRow τ) (mate τ) q (tones n x.rows) := by
  refine ⟨z.loaded.shape (Refill.odd _ _),Refill.odd _ _,z.gates,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact z.gate_pin a
  · rintro _ ⟨a,rfl⟩
    let k := z.hubs.ofAxis (gate τ a)
    have e : z.hubs.hub k = gate τ a := z.gate_pin a
    refine ⟨?_,?_,?_⟩
    · rw [e,z.gates.onGate _ ⟨a,rfl⟩]
      exact one_ne_zero
    · rw [e]
      exact z.silent _ ⟨a,rfl⟩
    · intro j b
      have y : f j.val = gate τ a := (congrArg z.hubs.hub b).trans e
      have d := (z.gate_eq a j.val).mp y
      rw [show τ.snd (.inr a) = gate τ a from rfl,mate_gate]
      exact d.resolve_right (fun v => j.property (y.trans v.symm))
  · rintro _ ⟨a,rfl⟩
    rw [outputs,Wedge.leaves,z.hub_part]
    change G (f (gate τ a)) = leaf F q (tones n x.rows) (f (gate τ a)) (Reader.part f (f (gate τ a)))
    rw [z.gate_pin,z.gate_leaf]

theorem meaning_join :
    Spin.Parallel P₀ (Join (outputs f G) (others z.hubs (dummyRow τ))) := by
  have a : Join (outputs f G) (others z.hubs (dummyRow τ)) = Join G (present τ f) := by
    apply Join.names (f:=Subtype.val) (g:=z.hubs.ofAxis)
    · intro k y
      exact ⟨⟨k.property,y⟩,z.hubs.own k,rfl⟩
    intro i h
    refine ⟨?_,h.1⟩
    change ¬dummyRow τ (f i)
    rw [h.1]
    exact h.2
  rw [a]
  exact z.raw

end Global

end

end NR53.Branched.Restart
