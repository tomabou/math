import NR53.InitLabMixRead
import NR53.TieLabCompatible
import NR53.TieLabMerge
import NR53.DuoExtract

/-! Duplicate turns at a fixed pivot collapse to one local lift while leaving the virtual terminal cards intact. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Mixed
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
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
variable {C Z₀ Z₁ : Form F (I → F)} {ρ ρ' : I → I}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}
open scoped Classical
variable {v' : I → F} {l' : ℤ} {h' : v' j = 1} {o : ℕ}
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {A₂ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {d₀ d₁ d₂ d₃ : Upper I} {κ : Archive F I}

theorem fuse (m : Logbook xs d₀ ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (f : xs = b::ys) (d : b.domain = d₀.zone) (r : b.center = j)
    (g : j ∈ d₀.zone) (z : K.val = 0) (u : v' j = 1)
    (small : ∀ i ∉ d₀.zone, v' i = 0) (h : Allowed p s j v') (a : 0 < l') :
    ∃ d₁ Q₀, Logbook (joined ⟨d₀.zone,j,p j,l',v'⟩ b::ys) d₁ ρ π (stretch p j l') s Q₀
      (A₀.trans (liftAt K j v' u)) ∧ Across (.rise l' d₀) d₁ ∧
      Parallel Q₀ (installed P₀ p K j v') := by
  induction m with
  | void | pair | cut => contradiction
  | merge t w e a b _ _ =>
    exact (strict_both t.under w.under e a b (by rw [f]; exact List.mem_cons_self ..) d).elim
  | @raise xs d₀ ρ π p s P₀ A₀ l k v e A child pos held allow legal off cross low all _ =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj f
    change k = j at r
    subst k
    rw [twice,fold_lifts z e u]
    have vb : ∀ i ∉ d₀.zone, splice j v v' i = 0 := by
      intro i hi
      have n : j ≠ i := by rintro rfl; exact hi held
      simp [splice,low i hi,small i hi,axis,n]
    have good := rejoin child.clean.build.good o legal allow (all 1 zero_lt_one) pos u h
    exact ⟨_,_,.raise child (add_pos pos a) held (allowed allow h pos u).1 legal off cross vb good,
      .join,fuse_raw z u⟩
  | @adjust xs d₀ ρ ρ' π p s π' q t P₀ A₀ old odd eq ih =>
    obtain ⟨d₁,Q₀,w,c,x⟩ := ih odd f d g small (Fold.regional g (fun i h => ⟨(eq i h).1,(eq i h).2.1,(eq i h).2.2.1⟩) small h)
    refine ⟨d₁,Q₀,.adjust w odd ?_,c,?_⟩
    · rw [c.zone]
      intro i h
      exact ⟨(eq i h).1,(Fold.afterwards (j:=j) (l:=l') (fun i h => ⟨(eq i h).1,(eq i h).2.1,(eq i h).2.2.1⟩) i h).2.1,(eq i h).2.2⟩
    · intro b y
      rw [x b y,installed_raw b y,installed_raw b y]

/-! An insertion folds the next genuine support and preserves its full-price image. -/
theorem push (m : Logbook xs d₀ ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ d₀.zone) (allow : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ d₀.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, d₀.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ d₀.zone, v i = 0)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j d₀.zone)) :
    Holds (Fold.insert ⟨d₀.zone,j,p j,l,v⟩ xs) (.rise l d₀) ρ π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  have step : Holds (⟨d₀.zone,j,p j,l,v⟩ :: xs) (.rise l d₀) ρ π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) :=
    ⟨_,_,.raise m pos held allow legal off cross small all,.refl,fun _ _ => Iff.rfl⟩
  cases xs with
  | nil => exact step
  | cons b ys =>
    rw [Fold.insert]
    split
    next e =>
      have d : b.domain = d₀.zone := e.2.symm
      have z := m.spans (List.mem_cons_self ..) d
      have f := no_contacts off (fun i k g t => cross _ _ (z i k g t))
      exact fuse m o rfl d e.1.symm held f h small allow pos
    exact step

theorem Holds.next (m : Holds xs d₀ ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (pos : 0 < l) (held : j ∈ d₀.zone) (allow : Allowed p s j v)
    (legal : Legal p s A) (off : ∀ i ∉ d₀.zone, A.val (axis F i) = 0)
    (cross : ∀ i k, d₀.full.together i k → A.val (axis F i) (axis F k) = 0)
    (small : ∀ i ∉ d₀.zone, v i = 0)
    (all : ∀ m : ℤ, 0 < m → Realizes (stretch p j m) s
        (installed P₀ p A j v) (stars F j d₀.zone)) :
    Holds (Fold.insert ⟨d₀.zone,j,p j,l,v⟩ xs) (.rise l d₀) ρ π (stretch p j l) s
      (installed P₀ p A j v) (A₀.trans (liftAt A j v h)) := by
  obtain ⟨d₁,Q₀,g,e,q⟩ := m
  have a := Fold.project q (show ValidAt d₀.zone Q₀ p s from e.zone ▸ g.clean.build.good)
    o legal allow (all 1 zero_lt_one)
  rw [← e.zone] at held off small a ⊢
  obtain ⟨γ,Q₁,d,c,b⟩ := push (h:=h) g o pos held allow legal off
    (fun _ _ r => cross _ _ (e.shape.cross r)) small a
  exact ⟨γ,Q₁,d,e.lift.trans c,fun w x => (b w x).trans (reflect_raw q w x)⟩

/-! Empty child intervals disappear without allocating false intermediate entries. -/
theorem combineHere (m : Logbook xs d₀ ρ π p s P₀ A₀) (n : Logbook ys d₁ ρ π p s P₁ A₁)
    (e : Disjoint d₀.zone d₁.zone) :
    Holds (ys++xs) (.merge d₀ d₁) ρ π p s (combine P₀ P₁) (A₀.trans A₁) := by
  by_cases a : d₀.zone.Nonempty
  · by_cases b : d₁.zone.Nonempty
    · exact ⟨_,_,.merge m n e a b,.refl,fun _ _ => Iff.rfl⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := n.absent b
    rw [List.nil_append,neutral_last]
    exact ⟨_,_,m,.left,fun _ _ => Iff.rfl⟩
  obtain ⟨rfl,rfl,rfl,rfl⟩ := m.absent a
  rw [List.append_nil,neutral_first]
  exact ⟨_,_,n,.right,fun _ _ => Iff.rfl⟩

theorem Holds.merge (m : Holds xs d₀ ρ π p s P₀ A₀) (n : Holds ys d₁ ρ π p s P₁ A₁)
    (e : Disjoint d₀.zone d₁.zone) :
    Holds (ys++xs) (.merge d₀ d₁) ρ π p s (combine P₀ P₁) (A₀.trans A₁) := by
  obtain ⟨γ,Q₀,g,d,a⟩ := m
  obtain ⟨δ,Q₁,h,f,b⟩ := n
  rw [← d.zone,← f.zone] at e
  obtain ⟨ζ,R₀,k,r,c⟩ := combineHere g h e
  exact ⟨_,_,k,(d.both f).trans r,fun w x => (c w x).trans (a.combine b w x)⟩

theorem Holds.adjust (m : Holds xs d₀ ρ π p s P₀ A₀)
    (odd : ∀ i, s i % 2 = 1) (eq : ∀ i ∈ d₀.zone, π i = π' i ∧ p i = q i ∧ s i = t i ∧ ρ i = ρ' i) :
    Holds xs d₀ ρ' π' q t P₀ A₀ := by
  obtain ⟨d₁,Q₀,g,d,a⟩ := m
  rw [← d.zone] at eq
  exact ⟨_,_,.adjust g odd eq,d,a⟩

/-! A real subtree can expose its leaves and contractions in the mixed recording format. -/
theorem Holds.origin (r : Holds xs d₁ ρ π p s P₀ A₀) (e : Across d₀ d₁) :
    Holds xs d₀ ρ π p s P₀ A₀ := by
  obtain ⟨_,_,b,q,p⟩ := r
  exact ⟨_,_,b,e.trans q,p⟩

theorem ordinary (m : Spin.Kept κ.Known r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1) :
    ∃ xs, xs.length = α.nodes ∧ Under α.zone xs ∧ Read κ o xs ∧
      Holds (Fold.fold xs) (.real α) ρ π p s P₀ A₀ := by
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
      exact (c.merge c' e).origin .real_merge
  | @raise o α π p s P₀ A₀ l j v h A child pos held allow legal off cross small _ all entry u =>
    obtain ⟨xs,n,d,b,c⟩ := u odd
    refine ⟨⟨α.zone,j,p j,l,v⟩::xs,by simp only [List.length_cons,n,Structure.nodes],?_,?_,?_⟩
    · intro a z
      rcases List.mem_cons.mp z with rfl|t
      · exact ⟨held,Set.Subset.refl _⟩
      exact d _ t
    · rw [Read,n]
      exact ⟨has_iff.mpr entry,b⟩
    exact (c.next odd pos held allow legal off cross small all).origin .real_lift
  | adjust _ a b u =>
    obtain ⟨xs,n,d,e,c⟩ := u a
    exact ⟨xs,n,d,e,c.adjust a (fun i h => ⟨(b i h).1,(b i h).2.1,(b i h).2.2,rfl⟩)⟩

/-! The original packet determines the normalized logbook of the exposed forest. -/
theorem forest (m : Upper.Kept κ.Known r o d₀ ρ π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1) :
    ∃ xs, xs.length = d₀.nodes ∧ Under d₀.zone xs ∧ Read κ o xs ∧
      Holds (Fold.fold xs) d₀ ρ π p s P₀ A₀ := by
  induction m with
  | real e => exact ordinary e odd
  | cut d h n v a =>
    exact ⟨[],rfl,by simp [Under],trivial,_,_,.cut d h n v a,.refl,fun _ _ => Iff.rfl⟩
  | merge _ _ e u v =>
    obtain ⟨xs,h,a,b,c⟩ := u odd
    obtain ⟨ys,h',a',b',c'⟩ := v odd
    refine ⟨ys++xs,by simp [h,h',Upper.nodes,add_comm],?_,?_,?_⟩
    · intro r y
      rcases List.mem_append.mp y with g|g
      · exact ⟨(a' _ g).1,(a' _ g).2.trans Set.subset_union_right⟩
      exact ⟨(a _ g).1,(a _ g).2.trans Set.subset_union_left⟩
    · rw [read_append,h]
      exact ⟨b',b⟩
    · rw [side_by_side a' a e.symm]
      exact c.merge c' e
  | @raise o d₀ ρ π p s P₀ A₀ l j v h A child pos held allow legal off cross small _ all entry u =>
    obtain ⟨xs,n,d,b,c⟩ := u odd
    refine ⟨⟨d₀.zone,j,p j,l,v⟩::xs,by simp only [List.length_cons,n,Upper.nodes],?_,?_,?_⟩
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

/-! Every two-axis interval lies entirely in a real pair whenever the cut classes have at least three axes. -/
def Spacious (d₀ : Upper I) :=
  Tests (fun _ _ => True) (fun _ α => ∀ i j, ¬α.zone ⊆ {i,j}) d₀

theorem Logbook.shadow (g : Logbook xs d₀ ρ π p s P₀ A₀)
    (u : Spacious d₀) (v : d₀.zone ⊆ {i,j}) :
    Ledger xs d₀.full π p s P₀ A₀ ∧ d₀.hidden = ∅ ∧
      ∀ r t, Tests r t d₀ → d₀.full.Pairs r := by
  induction g with
  | void => exact ⟨.void,rfl,fun _ _ _ => True.intro⟩
  | pair n h o => exact ⟨.pair n h o,rfl,fun _ _ t => t⟩
  | cut => exact (u _ _ v).elim
  | merge _ _ e a b x y =>
    obtain ⟨m,h,r⟩ := x u.1 (Set.subset_union_left.trans v)
    obtain ⟨n,k,t⟩ := y u.2 (Set.subset_union_right.trans v)
    exact ⟨.merge m n e a b,by rw [Upper.hidden,h,k,Set.empty_union],
      fun _ _ c => ⟨r _ _ c.1,t _ _ c.2⟩⟩
  | raise _ pos held allow legal off cross low all h =>
    obtain ⟨x,p,r⟩ := h u v
    exact ⟨.raise x pos held allow legal off cross low all,p,r⟩
  | adjust _ a e h =>
    obtain ⟨x,p,r⟩ := h u v
    exact ⟨.adjust x a (fun k m => ⟨(e k m).1,(e k m).2.1,(e k m).2.2.1⟩),p,r⟩

/-! A two-axis ledger determines the oriented pair of its original real leaf. -/
theorem oriented (g : Ledger xs α π p s P₀ A₀) (z : α.zone = {i,j}) :
    ∃ a₀ b₀, b₀ ≠ a₀ ∧ Similar α (.pair a₀ b₀) ∧ P₀ = leaf F π s a₀ {a₀,b₀} ∧
      ∀ r, α.Pairs r → r a₀ b₀ := by
  induction g with
  | void =>
    have b : i ∈ (Structure.void : Structure I).zone := by rw [z];simp
    exact False.elim b
  | @pair a b π p s n u o =>
    exact ⟨b,a,n,.refl,exchange_leaf (fun i v => ⟨(u i v).symm,rfl⟩),fun _ t => t⟩
  | merge a _ d u v => exact (a.no_merge u v d z).elim
  | @raise xs α π p s P₀ A₀ l k v h A child pos held allow legal off cross small all x =>
    have t : α.zone = {i,j} := z
    have a := no_contacts off (fun k m b c => cross _ _ ((child.pair_all t).2 k m b c))
    obtain ⟨a₀,b₀,d,q,rfl,k₀⟩ := x t
    have b : k ∈ ({a₀,b₀} : Set I) := (show α.zone = {a₀,b₀} from q.zone.symm) ▸ held
    exact ⟨_,_,d,Similar.peak_pair.trans q,pair_fixed h
      (Or.symm (show k = a₀ ∨ k = b₀ from b)) a p π s,k₀⟩
  | adjust _ _ u x =>
    obtain ⟨a₀,b₀,d,q,rfl,k₀⟩ := x z
    rw [← q.zone] at u
    exact ⟨_,_,d,q,exchange_leaf (fun i v => ⟨(u i v).1,(u i v).2.2⟩),k₀⟩

end NR53.Wedge.Spin.Deferred.Mixed
