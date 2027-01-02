import NR53.FoldSemantics
import NR53.FoldLedger
import NR53.FoldRead

/-! The structural information needed after a reduction of the forest. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
namespace Fold

section

structure Similar (α β : Structure I) : Prop where
  zone : β.zone = α.zone
  cross : ∀ ⦃i k⦄, β.together i k → α.together i k
  flat : ∀ ⦃s⦄, α.uniform s → β.uniform s
  edge : ∀ ⦃Z⦄, α.Closed Z → β.Closed Z

variable {γ δ : Structure I}
omit [Fintype I] [DecidableEq I] in
theorem Similar.refl : Similar α α := ⟨rfl,fun _ _ a => a,fun _ a => a,fun _ a => a⟩

omit [Fintype I] [DecidableEq I] in
theorem Similar.trans (x : Similar α β) (y : Similar β γ) : Similar α γ :=
  ⟨y.zone.trans x.zone,fun _ _ a => x.cross (y.cross a),fun _ a => y.flat (x.flat a),
   fun _ a => y.edge (x.edge a)⟩

omit [Fintype I] [DecidableEq I] in
theorem Similar.both (u : Similar α β) (v : Similar γ δ) :
    Similar (.merge α γ) (.merge β δ) := by
  refine ⟨by simp [Structure.zone,u.zone,v.zone],?_,?_,?_⟩
  · exact fun i k m => Or.imp (fun q => u.cross q) (fun q => v.cross q) (show _ ∨ _ from m)
  · intro s m
    rw [Structure.uniform] at m
    exact ⟨u.flat m.1,v.flat m.2⟩
  · intro Z m
    rw [Structure.Closed] at m
    exact ⟨u.edge m.1,v.edge m.2⟩

omit [Fintype I] [DecidableEq I] in
theorem Similar.lift (u : Similar α β) : Similar (.stretchBy l α) (.stretchBy l β) := by
  refine ⟨u.zone,?_,fun _ a => u.flat a,fun _ a => u.edge a⟩
  simp only [Structure.together,u.zone,imp_self,implies_true]

omit [Fintype I] [DecidableEq I] in
theorem Similar.left : Similar (.merge α .void) α :=
  ⟨by simp [Structure.zone],fun _ _ a => Or.inl a,fun _ a => (show _ ∧ _ from a).1,
    fun _ a => (show _ ∧ _ from a).1⟩

omit [Fintype I] [DecidableEq I] in
theorem Similar.right : Similar (.merge .void α) α :=
  ⟨by simp [Structure.zone],fun _ _ a => Or.inr a,fun _ a => (show _ ∧ _ from a).2,
    fun _ a => (show _ ∧ _ from a).2⟩

omit [Fintype I] [DecidableEq I] in
theorem Similar.join : Similar (.stretchBy l' (.stretchBy l α)) (.stretchBy (l+l') α) :=
  ⟨rfl,fun _ _ a => a,fun _ a => a,fun _ a => a⟩

omit [Fintype I] [DecidableEq I] in
theorem neutral_first : combine (neutral F I) P₀ = P₀ := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,g,rfl,rfl,rfl,rfl⟩
    simpa using g
  · exact fun g => ⟨0,0,w,b,1,1,x,y,⟨rfl,rfl,rfl,rfl⟩,g,(zero_add _).symm,
      (zero_add _).symm,(one_mul _).symm,(one_mul _).symm⟩

omit [Fintype I] [DecidableEq I] in
theorem neutral_last : combine P₀ (neutral F I) = P₀ := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,g,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    simpa using g
  · exact fun g => ⟨w,b,0,0,x,y,1,1,g,⟨rfl,rfl,rfl,rfl⟩,(add_zero _).symm,
      (add_zero _).symm,(mul_one _).symm,(mul_one _).symm⟩

end

/-! Eliminate a redundant upper level, even across local retunings. -/
section
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}

section

omit [Fintype I] in
theorem regional (g : j ∈ L)
    (eq : ∀ i ∈ L, π i = π' i ∧ p i = q i ∧ s i = t i)
    (small : ∀ i ∉ L, v i = 0) (h : Allowed q t j v) : Allowed p s j v := by
  intro i ne
  have b := eq i (by_contra (fun e => ne (small i e)))
  have c := eq j g
  rw [c.2.1,b.2.1,c.2.2,b.2.2]
  exact h _ ne

omit [Fintype I] in
theorem afterwards (eq : ∀ i ∈ L, π i = π' i ∧ p i = q i ∧ s i = t i) :
    ∀ i ∈ L, π i = π' i ∧ stretch p j l i = stretch q j l i ∧ s i = t i := by
  intro i g
  have a := eq i g
  exact ⟨a.1,by simp [stretch,a.2.1],a.2.2⟩

omit [Fintype I] in
theorem twice :
    stretch (stretch p j l) j l' = stretch p j (l+l') := by
  ext i
  simp only [stretch]
  split <;> omega

theorem Ledger.fuse (m : Ledger xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (f : xs = b::ys) (d : b.domain = α.zone) (r : b.center = j)
    (g : j ∈ α.zone) (z : K.val = 0) (u : v' j = 1)
    (small : ∀ i ∉ α.zone, v' i = 0) (h : Allowed p s j v') (a : 0 < l') :
    ∃ β Q₀, Ledger (joined ⟨α.zone,j,p j,l',v'⟩ b::ys) β π (stretch p j l') s Q₀
      (A₀.trans (liftAt K j v' u)) ∧ Similar (.stretchBy l' α) β ∧
      Parallel Q₀ (installed P₀ p K j v') := by
  induction m with
  | void | pair => contradiction
  | merge t w e a b _ _ =>
    exact (strict_both t.under w.under e a b (by rw [f]; exact List.mem_cons_self ..) d).elim
  | @raise xs α π p s P₀ A₀ l k v e A child pos held allow legal off cross low all _ =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    change k = j at r
    subst k
    rw [twice,fold_lifts z e u]
    have vb : ∀ i ∉ α.zone, splice j v v' i = 0 := by
      intro i hi
      have n : j ≠ i := by rintro rfl; exact hi held
      simp [splice,low i hi,small i hi,axis,n]
    have good := rejoin child.clean.built.good o legal allow (all 1 zero_lt_one) pos u h
    exact ⟨_,_,.raise child (add_pos pos a) held (allowed allow h pos u).1 legal off cross vb good,
      .join,fuse_raw z u⟩
  | @adjust xs α π p s π' q t P₀ A₀ old odd eq ih =>
    obtain ⟨β,Q₀,w,c,x⟩ := ih odd f d g small (regional g eq small h)
    refine ⟨β,Q₀,.adjust w odd ?_,c,?_⟩
    · rw [c.zone]
      exact afterwards eq
    · intro b y
      rw [x b y,installed_raw b y,installed_raw b y]

end

/-! Preservation of the mathematical state by one insertion. -/
def Represents (xs : List (Slip F I)) (α : Structure I) (π p s : I → ℤ)
    (P₀ : FamilyOut F I) (A₀ : Op) :=
  ∃ β Q₀, Ledger xs β π p s Q₀ A₀ ∧ Similar α β ∧ Parallel Q₀ P₀

theorem Ledger.push (m : Ledger xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone)) :
    Represents (insert ⟨α.zone,j,p j,l,v⟩ xs) (.stretchBy l α) π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  have step : Represents (⟨α.zone,j,p j,l,v⟩ :: xs) (.stretchBy l α) π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) :=
    ⟨_,_,.raise m pos held allow legal off cross small all,.refl,fun _ _ => Iff.rfl⟩
  cases xs with
  | nil => exact step
  | cons b ys =>
    rw [insert]
    split
    next e =>
      have d : b.domain = α.zone := e.2.symm
      have z := m.spans (List.mem_cons_self ..) d
      have f := no_contacts off (fun i k g t => cross _ _ (z i k g t))
      exact m.fuse o rfl d e.1.symm held f h small allow pos
    exact step

theorem Represents.next (m : Represents xs α π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ α.zone) (allow : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j α.zone)) :
    Represents (insert ⟨α.zone,j,p j,l,v⟩ xs) (.stretchBy l α) π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  obtain ⟨β,Q₀,g,e,q⟩ := m
  have a := project q (show ValidAt α.zone Q₀ p s from e.zone ▸ g.clean.built.good)
    o legal allow (all 1 zero_lt_one)
  rw [← e.zone] at held off small a ⊢
  obtain ⟨γ,Q₁,d,c,b⟩ := g.push (h:=h) o pos held allow legal off
    (fun _ _ r => cross _ _ (e.cross r)) small a
  exact ⟨γ,Q₁,d,e.lift.trans c,fun w x => (b w x).trans (reflect_raw q w x)⟩

/-! Merging two presentations, including empty supports. -/
theorem Ledger.combine (m : Ledger xs α π p s P₀ A₀) (n : Ledger ys β π p s P₁ A₁)
    (e : Disjoint α.zone β.zone) :
    Represents (ys++xs) (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁) := by
  by_cases a : α.zone.Nonempty
  · by_cases b : β.zone.Nonempty
    · exact ⟨_,_,.merge m n e a b,.refl,fun _ _ => Iff.rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := n.absent b
    rw [List.nil_append,neutral_last]
    exact ⟨_,_,m,.left,fun _ _ => Iff.rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := m.absent a
  rw [List.append_nil,neutral_first]
  exact ⟨_,_,n,.right,fun _ _ => Iff.rfl⟩

theorem Represents.merge (m : Represents xs α π p s P₀ A₀) (n : Represents ys β π p s P₁ A₁)
    (e : Disjoint α.zone β.zone) :
    Represents (ys++xs) (.merge α β) π p s (combine P₀ P₁) (A₀.trans A₁) := by
  obtain ⟨γ,Q₀,g,d,a⟩ := m
  obtain ⟨δ,Q₁,h,f,b⟩ := n
  rw [← d.zone,← f.zone] at e
  obtain ⟨ζ,R₀,k,r,c⟩ := g.combine h e
  exact ⟨_,_,k,(d.both f).trans r,fun w x => (c w x).trans (a.combine b w x)⟩

theorem Represents.adjust (m : Represents xs α π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (eq : ∀ i ∈ α.zone, π i = π' i ∧ p i = q i ∧ s i = t i) :
    Represents xs α π' q t P₀ A₀ := by
  obtain ⟨β,Q₀,g,d,a⟩ := m
  rw [← d.zone] at eq
  exact ⟨_,_,.adjust g odd eq,d,a⟩

/-! Reduction theorem for a stored forest and arbitrary changes of price outside its support. -/
section
variable {κ : Archive F I}

theorem forest (m : Kept κ.Known r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1) :
    ∃ xs, xs.length = α.nodes ∧ Under α.zone xs ∧ Read κ o xs ∧
      Represents (fold xs) α π p s P₀ A₀ := by
  induction m with
  | void => exact ⟨[],rfl,by simp [Under],trivial,_,_,.void,.refl,fun _ _ => Iff.rfl⟩
  | pair d u a =>
    exact ⟨[],rfl,by simp [Under],trivial,_,_,.pair d u a,.refl,fun _ _ => Iff.rfl⟩
  | merge _ _ e u v =>
    obtain ⟨xs,h,a,b,c⟩ := u odd
    obtain ⟨ys,h',a',b',c'⟩ := v odd
    refine ⟨ys++xs,by simp [h,h',Structure.nodes,add_comm],?_,?_,?_⟩
    · intro r y
      rcases List.mem_append.mp y with g|g
      · exact ⟨(a' _ g).1,(a' _ g).2.trans Set.subset_union_right⟩
      exact ⟨(a _ g).1,(a _ g).2.trans Set.subset_union_left⟩
    · rw [read_append,h]
      exact ⟨b',b⟩
    · rw [side_by_side a' a e.symm]
      exact c.merge c' e
  | @raise o α π p s P₀ A₀ l j v h A child pos held allow legal off cross small _ all entry u =>
    obtain ⟨xs,n,d,b,c⟩ := u odd
    refine ⟨⟨α.zone,j,p j,l,v⟩::xs,by simp only [List.length_cons,n,Structure.nodes],?_,?_,?_⟩
    · intro a z
      rcases List.mem_cons.mp z with rfl|t
      · exact ⟨held,Set.Subset.refl _⟩
      exact d _ t
    · rw [Read,n]
      exact ⟨has_iff.mpr entry,b⟩
    exact c.next odd pos held allow legal off cross small all
  | adjust _ a b u =>
    obtain ⟨xs,n,d,e,c⟩ := u a
    exact ⟨xs,n,d,e,c.adjust a b⟩

end

end

end Fold
end Spin

end NR53.Wedge
