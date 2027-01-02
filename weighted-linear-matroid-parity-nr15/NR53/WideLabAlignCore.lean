import NR53.WideLabAlignMotion
import NR53.SwapBlend

/-! Associativity of the response relation and centrality of a virtual leaf hold on both exterior components. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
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
namespace Upper
variable {c d₀ : Upper I} {ρ ρ' φ φ' : I → I}
variable {W : List I} {H K : Form F (I → F)} {Δ : Set I}
variable {J₀ J₁ C : Form F (I → F)} {R₀ R₁ : FamilyOut F I}
open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {σ : Session F I}
open scoped Classical
namespace Align
variable {u₀ u₁ u₂ u₃ : Upper I} {check : Check F I} {k₀ : ℤ}
local notation "Tab" => ℤ × Structure I
variable {T₀ T₁ : List (ℤ × Structure I)} {κ : (ℤ × Structure I) → ℕ}

section

omit [DecidableEq I] [Fintype I] in
theorem assoc (P₀ P₁ Q : FamilyOut F I) :
    combine P₀ (combine P₁ Q) = combine (combine P₀ P₁) Q := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,⟨_,_,_,_,_,_,_,_,d,e,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,a,d,rfl,rfl,rfl,rfl⟩,e,
      (add_assoc ..).symm,(add_assoc ..).symm,(mul_assoc ..).symm,(mul_assoc ..).symm⟩
  rintro ⟨_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,a,d,rfl,rfl,rfl,rfl⟩,e,rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,_,_,_,_,_,_,a,⟨_,_,_,_,_,_,_,_,d,e,rfl,rfl,rfl,rfl⟩,
    add_assoc ..,add_assoc ..,mul_assoc ..,mul_assoc ..⟩

omit [DecidableEq I] [Fintype I] in
theorem left_id (P₀ : FamilyOut F I) : combine (neutral F I) P₀ = P₀ := by
  funext w b x y
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,h,rfl,rfl,rfl,rfl⟩
    simpa using h
  intro h
  exact ⟨_,_,_,_,_,_,_,_,⟨rfl,rfl,rfl,rfl⟩,h,(zero_add _).symm,(zero_add _).symm,
    (one_mul _).symm,(one_mul _).symm⟩

theorem commute (P₀ : FamilyOut F I) :
    combine (leaf F p s j L) P₀ = combine P₀ (leaf F p s j L) := by
  have core : ∀ w b x y, leaf F p s j L w b x y → x ∈ stars F j L ∧ y = x := by
    rintro w b x y (⟨_,_,rfl,rfl⟩|⟨a,d,h,_,_,f,rfl⟩)
    · exact ⟨.inl rfl,rfl⟩
    exact ⟨.inr ⟨a,d,h,f⟩,rfl⟩
  funext w b x y
  apply propext
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,a,d,rfl,rfl,rfl,rfl⟩
    obtain ⟨h,rfl⟩ := core _ _ _ _ a
    exact ⟨_,_,_,_,_,_,_,_,d,a,add_comm ..,add_comm ..,
      (star_central h _).symm,(star_central h _).symm⟩
  rintro ⟨_,_,_,_,_,_,_,_,d,a,rfl,rfl,rfl,rfl⟩
  obtain ⟨h,rfl⟩ := core _ _ _ _ a
  exact ⟨_,_,_,_,_,_,_,_,a,d,add_comm ..,add_comm ..,star_central h _,star_central h _⟩

end

/-! Invert a retained record even through price and label adjustments. -/
theorem parts (v : Kept check r o (.merge c d₀) ρ π p s P₀ A₀) :
    ∃ Q R : FamilyOut F I, ∃ B G : Op,
      Kept check r o c ρ π p s Q B ∧ Kept check r (o+c.nodes) d₀ ρ π p s R G ∧
      Disjoint c.zone d₀.zone ∧ P₀ = combine Q R ∧ A₀ = B.trans G := by
  generalize h : Upper.merge c d₀ = z at v
  induction v with
  | merge u v a =>
    cases h
    exact ⟨_,_,_,_,u,v,a,rfl,rfl⟩
  | adjust _ w a y =>
    cases h
    obtain ⟨Q,R,B,G,u,v,t,rfl,rfl⟩ := y rfl
    exact ⟨_,_,_,_,u.adjust w (fun i e => a i (.inl e)),v.adjust w (fun i e => a i (.inr e)),
      t,rfl,rfl⟩
  | _ => cases h

theorem clear (v : Kept check r o (.cut l α) ρ π p s P₀ A₀) (o' : ℕ) :
    Kept check r o' (.cut l α) ρ π p s P₀ A₀ ∧ A₀ = LinearEquiv.refl _ _ ∧
      ∀ Q : FamilyOut F I, combine P₀ Q = combine Q P₀ := by
  generalize h : Upper.cut l α = z at v
  induction v with
  | cut a b c d e =>
    cases h
    exact ⟨.cut a b c d e,rfl,commute⟩
  | adjust _ w a y =>
    cases h
    exact ⟨(y rfl).1.adjust w a,(y rfl).2⟩
  | _ => cases h

def Preserves (F : Type) [Field F] [DecidableEq F] (c d₀ : Upper I) : Prop :=
  ∀ {check : Check F I} {r o ρ π p s P₀ A₀}, Kept check r o c ρ π p s P₀ A₀ →
      Kept check r o d₀ ρ π p s P₀ A₀

theorem lift (u : Motion c d₀) (w : Preserves F c d₀) :
    Preserves F (.rise l c) (.rise l d₀) := by
  intro check r o ρ π p s P₀ A₀ v
  generalize h : Upper.rise l c = z at v
  obtain ⟨e,_,b,t,_⟩ := u.props
  induction v with
  | raise v a f d l₀ o₀ j y r₁ r₂ k =>
    cases h
    rw [e] at f o₀ y r₂ k
    rw [b] at k
    exact .raise (w v) a f d l₀ o₀ (fun i h x => j i h ((t i h).mpr x)) y r₁ r₂ k
  | adjust _ y a ih =>
    cases h
    rw [u.lift.props.1] at a
    exact (ih rfl).adjust y a
  | _ => cases h

/-! The complete upper operator, its tape and all four labels survive the reordering. -/
theorem Motion.keeps (F : Type) [Field F] [DecidableEq F] (u : Motion c d₀) :
    Preserves F c d₀ := by
  induction u with
  | stay => exact fun h => h
  | next _ _ a b => exact fun h => b (a h)
  | lift u y => exact Align.lift u y
  | join a b h k =>
    intro check r o ρ π p s P₀ A₀ src
    obtain ⟨Q,R,B,G,u,v,t,rfl,rfl⟩ := parts src
    rw [a.props.1,b.props.1] at t
    rw [a.props.2.2.1] at v
    exact .merge (h u) (k v) t
  | unit =>
    intro check r o ρ π p s P₀ A₀ src
    rw [← left_id P₀]
    exact Kept.merge (.real .void) src (Set.empty_disjoint _)
  | rotate a b c =>
    intro check r o ρ π p s P₀ A₀ src
    obtain ⟨Q,_,B,_,u,v₁,t,rfl,rfl⟩ := parts src
    obtain ⟨R,S,G,H,v,w,y,rfl,rfl⟩ := parts v₁
    change Disjoint _ (b.zone ∪ c.zone) at t
    obtain ⟨m,n⟩ := Set.disjoint_union_right.mp t
    rw [assoc]
    rw [add_assoc] at w
    exact Kept.merge (A₀:=B.trans G) (A₁:=H) (.merge u v m) w (Set.disjoint_union_left.mpr ⟨n,y⟩)
  | trade a l α c =>
    intro check r o ρ π p s P₀ A₀ src
    obtain ⟨_,S,_,H,u₁,v,t,rfl,rfl⟩ := parts src
    obtain ⟨Q,R,B,G,u,w,y,rfl,rfl⟩ := parts u₁
    change Disjoint (a.zone ∪ α.zone) _ at t
    obtain ⟨m,n⟩ := Set.disjoint_union_left.mp t
    obtain ⟨w,rfl,eq⟩ := clear w (o+(Upper.merge a c).nodes)
    rw [← assoc,eq S,assoc]
    exact Kept.merge (A₀:=B.trans H) (A₁:=.refl _ _) (.merge u v m) w (Set.disjoint_union_left.mpr ⟨y,n.symm⟩)

/-! A footer lists the cut roots whose first surviving ancestor is the same upper vertex. -/
def footer (c : Upper I) (ls : List (ℤ × Structure I)) :=
  ls.foldl (fun b h => .merge b (.cut h.1 h.2)) c

theorem by_append (c : Upper I) (T₀ T₁ : List (ℤ × Structure I)) :
    footer c (T₀++T₁) = footer (footer c T₀) T₁ := List.foldl_append ..

theorem Motion.extend (u : Motion c d₀) (ls : List (ℤ × Structure I)) :
    Motion (footer c ls) (footer d₀ ls) := by
  induction ls generalizing c d₀ with
  | nil => exact u
  | cons a ls ih => exact ih (u.join (.stay (.cut a.1 a.2)))

theorem Motion.shuffle (u : T₀.Perm T₁) (c : Upper I) :
    Motion (footer c T₀) (footer c T₁) := by
  induction u generalizing c with
  | nil => exact .stay _
  | cons a _ ih => exact ih (.merge c (.cut a.1 a.2))
  | swap a b l => exact (Motion.trade c b.1 b.2 (.cut a.1 a.2)).extend l
  | trans _ _ a b => exact .next (a c) (b c)

theorem Motion.early (c d₀ : Upper I) (ls : List (ℤ × Structure I)) :
    Motion (.merge (footer c ls) d₀) (footer (.merge c d₀) ls) := by
  induction ls using List.reverseRecOn with
  | nil => exact .stay _
  | append_singleton ls x ih =>
    rw [by_append,by_append]
    exact .next (.trade _ x.1 x.2 d₀) (.join ih (.stay _))

theorem Motion.late (c d₀ : Upper I) (ls : List (ℤ × Structure I)) :
    Motion (.merge c (footer d₀ ls)) (footer (.merge c d₀) ls) := by
  induction ls using List.reverseRecOn with
  | nil => exact .stay _
  | append_singleton ls x ih =>
    rw [by_append,by_append]
    exact .next (.rotate c _ (.cut x.1 x.2)) (.join ih (.stay _))

theorem Motion.combine (c d₀ : Upper I) (ls rs : List (ℤ × Structure I)) :
    Motion (.merge (footer c ls) (footer d₀ rs)) (footer (.merge c d₀) (ls++rs)) := by
  rw [by_append]
  exact .next (.late ..) ((early c d₀ ls).extend rs)

theorem Motion.place (κ : (ℤ × Structure I) → ℕ) (c : Upper I) (ls : List (ℤ × Structure I)) :
    ∃ ys : List (ℤ × Structure I), ys.Pairwise (fun i j => κ i ≤ κ j) ∧
      Motion (footer c ls) (footer c ys) := by
  let f := fun i j => decide (κ i ≤ κ j)
  have u : (ls.mergeSort f).Pairwise (fun i j => f i j = true) := by
    apply List.pairwise_mergeSort
    · intro i j k; simp only [f,decide_eq_true_eq];exact Nat.le_trans
    intro i j; simp only [f,Bool.or_eq_true,decide_eq_true_eq];exact Nat.le_total _ _
  exact ⟨_,by simpa [f] using u,shuffle (List.mergeSort_perm ls f).symm c⟩

/-! Except for a final footer, no virtual leaf is exposed at the root of a normalized upper tree. -/
inductive Core (κ : (ℤ × Structure I) → ℕ) : Upper I → Prop
  | real (a : Structure I) : Core κ (.real a)
  | join {a b : Upper I} (u : Core κ a) (v : Core κ b) : Core κ (.merge a b)
  | lift {a : Upper I} {l : ℤ} {ls : List (ℤ × Structure I)}
      (u : Core κ a) (w : ls.Pairwise (fun i j => κ i ≤ κ j)) :
      Core κ (.rise l (footer a ls))

def Sorted (κ : (ℤ × Structure I) → ℕ) (d₀ : Upper I) :=
  ∃ c ls, d₀ = footer c ls ∧ Core κ c ∧ ls.Pairwise (fun i j => κ i ≤ κ j)

theorem standard (κ : (ℤ × Structure I) → ℕ) (c : Upper I) :
    ∃ d₀, Motion c d₀ ∧ Sorted κ d₀ := by
  induction c with
  | real a => exact ⟨_,.stay _,_,[],rfl,.real a,.nil⟩
  | cut l a => exact ⟨_,.unit _,.real .void,[(l,a)],rfl,.real _,List.pairwise_singleton ..⟩
  | merge a b u v =>
    obtain ⟨_,h,c,xs,rfl,f,_⟩ := u
    obtain ⟨_,k,d,ys,rfl,t,_⟩ := v
    obtain ⟨ls,r,z⟩ := Motion.place κ (.merge c d) (xs++ys)
    exact ⟨_,(h.join k).next ((Motion.combine c d xs ys).next z),_,ls,rfl,.join f t,r⟩
  | rise l a u =>
    obtain ⟨_,h,c,xs,rfl,f,r⟩ := u
    exact ⟨_,h.lift,_,[],rfl,.lift f r,.nil⟩

end Align
end Upper

end NR53.Wedge.Spin.Deferred
