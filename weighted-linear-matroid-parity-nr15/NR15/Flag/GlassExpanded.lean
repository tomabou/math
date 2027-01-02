import NR15.Flag.GlassUnlit

/-! NR53.InitLabPeriodExpandedDepot with the weakened output type
of GlassUnlit. In particular the entrance to the search does not need
the units of already consumed gates to be black. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
open Wedge.Recover
variable {M : Mem ℕ} {c : Stock F} {mask : Mem Bool}
  {Y : Tagged F (Fin n) (Fin m)} {γ : Fin n → Bool} {W : Finset (Fin n)}
  {l₀ : IndexStack F} {α₀ : Fin n → Fin m → Prop}
variable {len : Mem ℕ} {D t H N : ℕ}
variable {K : Set (Fin n)} {δ : ℝ}
variable {real : Mem ℕ} {y y₀ : Cabinet F}
open Restart
variable {Ω : Form F (Fin n → F)} {i₂ : Fin n} {u₀ : Mem F} {i₀ : ↥S}
namespace Bound.Unlit

namespace Landing
variable (u : Landing τ x X root p P B Ω)

include u

theorem outer (a : ↥S) :
    Refill.Branch x (topForm Ω B) root (leafFees n x.table) p x.count B
      (gate τ a) {gate τ a,Units τ a}
      (leaf F p (tones n x.rows) (gate τ a) {gate τ a,Units τ a}) := by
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
    .leaf y (fun i => by rw [u.off _ (gate_out _ _),gate_label,u.outer_name]; exact loc i) (fun _ e => by rw [h _ e]; rfl) ?_ ?_,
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
  · exact fun _ e _ i₂ => u.top_blank a (Or.symm e) (Or.symm i₂)
  · intro i e
    exact u.built.confined.axis (by rw [u.area];exact go i e)

theorem end_cross (z : ¬X.full.together i i₂) :
    topForm Ω B i i₂ = Spin.mat B (axis F i) ⬝ᵥ Spin.physical Ω *ᵥ Spin.mat B (axis F i₂) := by
  by_cases a : i ∈ realm τ
  · by_cases b : i₂ ∈ realm τ
    · rw [← u.area] at a b
      exact upper_cross_read u.built a b z Ω
    change (Spin.forestForm Ω B).val (axis F i) (axis F i₂) = _
    rw [Form.skew,Spin.physical,(Ω.table_alt (axis F)).skew]
    exact congrArg Neg.neg (u.free b i)
  exact u.free a i₂

end Landing

/-! Take the actual fixed points after adding the dormant leaves. Their joined family equals the exposed forest family. -/
structure Expanded (τ : Reprice.Task (Ordinary.Name m S) n) (x : Refill.File F)
    (X : Upper (Fin n)) (root : Fin n → Fin n) (p : Fin n → ℤ) (P : FamilyOut F (Fin n))
    (B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) (Ω : Form F (Fin n → F))
    (f : Fin n → Fin n) (G : Fin n → FamilyOut F (Fin n)) : Prop
    extends Landing τ x X root p P B Ω where
  fixed : ∀ i, f (f i) = f i
  here : ∀ i, i ∈ realm τ ↔ f i ∈ realm τ
  group : ∀ i i₂, X.full.together i i₂ → f i = f i₂
  together : ∀ i ∈ realm τ, ∀ i₂ ∈ realm τ, f i = f i₂ → X.full.together i i₂
  part : ∀ i₂, f i₂ = i₂ → Refill.Branch x (topForm Ω B) root (leafFees n x.table)
    p x.count B i₂ (Reader.part f i₂) (G i₂)
  raw : Spin.Parallel P (Join G (present τ f))

theorem Landing.full (u : Landing τ x X root p P B Ω)
    (b : Tops x (topForm Ω B) root (origins x n) p x.count X.full B P f G) :
    ∃ a T, Expanded τ x X root p P B Ω a T := by
  have ar : X.full.zone = realm τ := u.area
  let g := f
  let T := G
  change Tops x (topForm Ω B) root (origins x n) p x.count X.full B P g T at b
  let f := paste (realm τ) g (Recording.label τ)
  let V := fun j => leaf F p (tones n x.rows) j (Reader.part f j)
  let G := paste (realm τ) T V
  have yes (i) (a : i ∈ realm τ) : f i = g i := paste_left a
  have no (i) (a : i ∉ realm τ) : f i = Recording.label τ i := ite_eq_right a
  have fixed (i) : f (f i) = f i := by
    by_cases a : i ∈ realm τ
    · have h := b.split.inside i (ar.symm ▸ a)
      rw [yes i a,yes _ (u.area ▸ h.1),h.2]
    obtain ⟨i₂,rfl|rfl⟩ := external a
    · rw [no _ a,unit_label,no _ (gate_out _ _),gate_label]
    rw [no _ a,gate_label,no _ a,gate_label]
  have atHome (i) : i ∈ realm τ ↔ f i ∈ realm τ := by
    by_cases a : i ∈ realm τ
    · rw [yes _ a]
      exact iff_of_true a (u.area ▸ (b.split.inside _ (ar.symm ▸ a)).1)
    rw [no _ a]
    obtain ⟨i₂,rfl|rfl⟩ := external a
    · rw [unit_label];exact iff_of_false a (gate_out _ _)
    rw [gate_label]
  have pair (i₂) (a : i₂ ∉ realm τ) (h : f i₂ = i₂) : ∃ t, i₂ = gate τ t := by
    rw [no _ a] at h
    obtain ⟨t,rfl|rfl⟩ := external a
    · exact ⟨_,h.symm.trans (unit_label _ _)⟩
    exact ⟨_,rfl⟩
  have tags : present τ f = centers g X.zone := by
    ext i₂
    constructor
    · rintro ⟨w,h⟩
      have z : i₂ ∈ realm τ := by
        by_contra e
        exact h (pair i₂ e w)
      exact ⟨u.area.symm ▸ z,(yes _ z).symm.trans w⟩
    intro h
    have z : i₂ ∈ realm τ := u.area ▸ h.1
    exact ⟨(yes _ z).trans h.2,real_active τ z⟩
  refine ⟨f,G,u,fixed,atHome,?_,?_,?_,?_⟩
  · intro i i₂ h
    obtain ⟨a,d⟩ := Spin.Structure.member h
    rw [yes _ (u.area ▸ a),yes _ (u.area ▸ d)]
    exact (b.split.same _ a _ d).mpr h
  · intro i a i₂ d
    rw [yes _ a,yes _ d]
    exact (b.split.same _ (ar.symm ▸ a) _ (ar.symm ▸ d)).mp
  · intro i₂ h
    by_cases a : i₂ ∈ realm τ
    · have m : i₂ ∈ centers g X.zone := ⟨u.area.symm ▸ a,(yes _ a).symm.trans h⟩
      have t : Reader.part f i₂ = Reader.part g i₂ := by
        ext i
        constructor
        · intro y
          have e := (atHome i).mpr ((show f i = i₂ from y).symm ▸ a)
          exact (yes _ e).symm.trans y
        intro y
        exact (yes _ (u.area ▸ b.split.closed m y)).trans y
      rw [t,show G i₂ = T i₂ from paste_left a]
      exact b.part _ m
    obtain ⟨j,rfl⟩ := pair i₂ a h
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

/-! Extend the represented view to the full cabinet while retaining the original alternating form on the root. -/
namespace Expanded
variable (z : Expanded τ x X root p P B Ω f G)

section

include z

theorem live (i) : Live x n x.count i (f i) (p i) :=
  (z.part _ (z.fixed _)).live i rfl

theorem past (i) : TrueDepth (x.pile n x.count i) ∧
    leafFees n x.table i = originalPrice i (f i) (p i) (x.pile n x.count i) :=
  (z.part _ (z.fixed _)).past i rfl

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

theorem same (d : f i = f i₂) : Spin.physical Ω i i₂ = 0 := by
  by_cases a : i ∈ realm τ
  · exact z.blank _ _ (z.together _ a _ ((z.here i₂).mpr (d ▸ (z.here i).mp a)) d)
  obtain ⟨b,c⟩ := z.gate_outside a
  have e := (z.gate_eq b i).mp c
  have v := (z.gate_eq b i₂).mp (d.symm.trans c)
  have y (a) (j : Fin n) : Spin.physical Ω (gate τ a) j = 0 := z.silent _ ⟨a,rfl⟩ j
  rcases e with rfl|rfl <;> rcases v with rfl|rfl
  · exact Ω.alt _
  · change Ω.val (axis F _) (axis F _) = _
    rw [Form.skew]
    exact (congrArg Neg.neg (y _ _)).trans neg_zero
  · exact y _ _
  · exact y _ _

theorem gate_leaf (a) :
    G (gate τ a) = leaf F p (tones n x.rows) (gate τ a) (Reader.part f (gate τ a)) := by
  have m := (z.part _ (z.gate_pin a)).shelf
  have e : (x.pile n x.count (gate τ a)).1 = 0 := by rw [z.external_pile (gate_out _ _)];rfl
  cases m with
  | flat _ _ _ g => exact g
  | high b _ pos l =>
    have h := l _ b
    omega

end

/-! Use exactly the nonpivot coordinates as tips and join the components on the real side of the gate partition. -/
section

def hubs (z : Expanded τ x X root p P B Ω f G) : Hubs (Restart.family τ Ω f) (Main f) where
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
    obtain ⟨i₂,g,h⟩ := (z.part _ i.property).shelf.other
    exact ⟨⟨i₂,fun a => h (a.symm.trans g)⟩,Subtype.ext g⟩
  direction _ := rfl

include z

theorem hub_part (i₂ : Main f) :
    {i | z.hubs.ofAxis i = i₂} = Reader.part f i₂.val := by
  ext i
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem loaded :
    Loaded z.hubs (tones n x.rows) p (x.pile n x.count) (outputs f G) := by
  intro i₂
  rw [z.hub_part i₂]
  exact (z.part _ i₂.property).shelf

theorem gates : AllGates (Restart.family τ Ω f) (dummyRow τ) := (Restart.Global.sources τ Ω f).mpr z.silent

theorem auxiliary : Front.Auxiliary z.hubs (outputs f G) (dummyRow τ) (mate τ) p (tones n x.rows) := by
  refine ⟨z.loaded.shape (Refill.odd _ _),Refill.odd _ _,z.gates,?_,?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact z.gate_pin a
  · rintro _ ⟨a,rfl⟩
    let i₂ := z.hubs.ofAxis (gate τ a)
    have e : z.hubs.hub i₂ = gate τ a := z.gate_pin a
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
    change G (f (gate τ a)) = leaf F p (tones n x.rows) (f (gate τ a)) (Reader.part f (f (gate τ a)))
    rw [z.gate_pin,z.gate_leaf]

theorem meaning_join :
    Spin.Parallel P (Join (outputs f G) (others z.hubs (dummyRow τ))) := by
  have a : Join (outputs f G) (others z.hubs (dummyRow τ)) = Join G (present τ f) := by
    apply Join.names (f:=Subtype.val) (g:=z.hubs.ofAxis)
    · intro i₂ y
      exact ⟨⟨i₂.property,y⟩,z.hubs.own i₂,rfl⟩
    intro i h
    refine ⟨?_,h.1⟩
    change ¬dummyRow τ (f i)
    rw [h.1]
    exact h.2
  rw [a]
  exact z.raw

end

/-! Read the refreshed board, its marks and all piles in the same coordinates as the auxiliary physical family. -/
section

include z

theorem line (i : Fin n) : x.line i.val = x.cell i.val x.count :=
  tab_in _ _ (i.isLt.trans_eq z.size.symm)

theorem head (i : Fin n) : x.heads i.val = (f i).val := by
  rw [File.heads,tab_in _ _ (i.isLt.trans_eq z.size.symm),z.line]
  exact (z.live i).head

theorem fee (i : Fin n) : x.fees i.val = p i := by
  rw [File.fees,tab_in _ _ (i.isLt.trans_eq z.size.symm),z.line]
  exact (z.live i).price

theorem tower (i : Fin n) : x.towers i.val = x.pile n x.count i := by
  rw [File.towers,tab_in _ _ (i.isLt.trans_eq z.size.symm),z.line]
  rfl

theorem price : evalAt n x.fees = p := funext z.fee

theorem decode : piles n (Branched.start (Restart.depot x b u₀) 0) = x.pile n x.count := funext z.tower

theorem inputOK (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows) : InputOK z.hubs (Restart.board x u₀) := by
  refine ⟨z.size,z.small,z.head,fun _ _ => z.stored.get z.legal (y:=Restart.board x u₀) rfl rfl
    (Set.mem_univ _) (Set.mem_univ _),a,?_,?_⟩
  · rw [Restart.side_eq]
    intro i j h
    have e := (z.legal i j h).2
    change rowBits n x.rows j = !(rowBits n x.rows i)
    cases u : rowBits n x.rows i <;> cases v : rowBits n x.rows j <;>
      simp [tones,signs,u,v] at e ⊢
  · obtain ⟨b,h⟩ := g
    refine ⟨b,?_⟩
    rw [Restart.side_eq]
    intro i u
    have t : dummyRow τ i := Classical.byContradiction (fun e => u (z.gates.offGate _ e))
    obtain ⟨i₂,rfl⟩ := t
    exact h _

theorem stacked (a : Restart.Marks τ u₀) (g : UniformGate τ x.rows) :
    Stacked z.hubs (Branched.start (Restart.depot x b u₀) 0) (outputs f G) := by
  refine ⟨⟨z.inputOK a g,?_,?_,?_⟩,?_,?_⟩
  · intro i j t
    change 0 ≤ x.fees i.val + x.fees j.val
    rw [z.fee,z.fee]
    exact (z.legal i j t).1
  · intro i t
    have b : dummyRow τ i := Classical.byContradiction (fun e => t (z.gates.offGate _ e))
    change 0 ≤ (0:ℤ) + x.fees i.val
    rw [z.fee,z.quiet _ b,add_zero]
  · intro i
    change tint (x.fees (f i).val) = tint (x.fees i.val)
    rw [z.fee,z.fee]
    apply Fin.ext
    change (p (f i) % 2).toNat = (p i % 2).toNat
    rw [(z.part _ (z.fixed i)).tint i rfl]
  · exact fun _ _ t => z.same (congrArg Subtype.val t)
  · rw [Restart.paint,z.decode]
    exact z.price.symm ▸ z.loaded

end

end Expanded

end Bound.Unlit

end NR53.Branched.Rescan.Period

