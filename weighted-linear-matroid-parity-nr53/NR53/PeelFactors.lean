import NR53.PeelSlip

/-! Every factor of a two-axis subtree is an ordinary shear. All alternating corrections vanish on the pair by the no-internal-contact condition. -/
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
variable {a b c : Slip F I} {xs ys zs : List (Slip F I)}
variable {m : I} {f₀ : I → F}
variable {R S : Four F}
variable {a₀ b₀ : I}

inductive PairProduct : List (Slip F I) → Op → Prop where
  | nil : PairProduct [] (LinearEquiv.refl _ _)
  | step {a : Slip F I} {xs : List (Slip F I)}
      {A : Form F (I → F)} {B : Op} (g : PairProduct xs B)
      (h : a.values a.center = 1) (here : a.center ∈ a.domain)
      (tiny : Tiny a.domain) (off : ∀ i ∉ a.domain, a.values i = 0) (z : A.val = 0) :
      PairProduct (a::xs) (B.trans (liftAt A a.center a.values h))

theorem PairProduct.append (b : PairProduct xs A₀) (c : PairProduct ys A₁) :
    PairProduct (ys ++ xs) (A₀.trans A₁) := by
  induction c with
  | nil => exact b
  | step _ h e a v z ih => exact .step ih h e a v z

theorem PairProduct.inside (b : PairProduct xs A₀) (x : Under L xs) : Confined A₀ L := by
  induction b with
  | nil => exact confined_id _ _
  | @step a xs A B _ h e t u z ih =>
    apply (ih (fun b v => x b (List.mem_cons_of_mem a v))).thenOp
    have off (i) (_ : i ∉ a.domain) : A.val (axis F i) = 0 := by rw [z];rfl
    exact (isolated (h:=h) e off u).more (x a (List.mem_cons_self ..)).2

theorem Ledger.pairProduct (g : Ledger xs α π p s P₀ A₀) (z : Tiny α.zone) : PairProduct xs A₀ := by
  obtain ⟨i,j,z⟩ := z
  induction g with
  | void | pair => exact .nil
  | merge a _ d u v => exact (a.no_merge u v d z).elim
  | @raise xs α π p s P₀ A₀ l k v h A child pos held allow legal off cross small all x =>
    have t : α.zone = {i,j} := z
    exact .step (x t) h held ⟨_,_,t⟩ small
      (no_contacts off (fun k m b c => cross _ _ ((child.pair_all t).2 k m b c)))
  | adjust _ _ _ x => exact x z

/-! Pull a physical alternating form back through inverse pair shears. The diagonal vanishes in every characteristic. -/
def cutEntry (a : Slip F I) (C : Matrix I I F) :=
  Matrix.of fun i j =>
    C i j - offset a.center a.values i * C a.center j - offset a.center a.values j * C i a.center

def cutMatrix (xs : List (Slip F I)) (C : Matrix I I F) := xs.foldr cutEntry C

theorem vacuous (z : A.val = 0) (h : v j = 1) (x : D) :
    liftAt A j v h x = push (rebase j v) x := by
  change push _ (A.C _) = _
  rw [empty_C z]
  rfl

theorem only_shear (z : A.val = 0) (h : v k = 1) (B : Op) (i j : I) :
    physical (form ((liftAt A k v h).trans B)) i j =
      physical (form B) i j + offset k v i * physical (form B) k j +
        offset k v j * physical (form B) i k := by
  refine Eq.trans ?_ (rebase_entry (form B) k v i j)
  change (form ((liftAt A k v h).trans B)).val (axis F i) (axis F j) =
    (form B).val (rebase k v (axis F i)) (rebase k v (axis F j))
  simp only [form_apply,LinearEquiv.trans_apply,vacuous z h,map_mul,push_gen,map_one]

theorem cut_one (z : A.val = 0) (h : a.values a.center = 1) (B : Op) :
    cutEntry a (physical (form ((liftAt A a.center a.values h).trans B))) =
      physical (form B) := by
  ext i j
  simp only [cutEntry,Matrix.of_apply,only_shear z h,
    show offset a.center a.values a.center = 0 from by simp [offset,h,axis],
    show physical (form B) a.center a.center = 0 from (form B).alt _]
  ring

theorem PairProduct.cuts (g : PairProduct xs A₀) (B : Op) :
    cutMatrix xs (physical (form (A₀.trans B))) = physical (form B) := by
  induction g generalizing B with
  | nil => rfl
  | @step a xs A B₀ _ h e t u z ih =>
    change cutEntry a (cutMatrix xs (physical (form
      (B₀.trans ((liftAt A a.center a.values h).trans B))))) = _
    rw [ih,cut_one z h]

/-! Two field elements per physical axis suffice to record the inverse basis changes on the pairs. A final entry takes four old entries, even if a tower is arbitrarily tall. -/
section
variable {μ : I → I} {χ : I → Bool} {K₀ : Matrix I I F} {r₀ : I → F × F}

def Partners (μ : I → I) (xs : List (Slip F I)) :=
  ∀ a ∈ xs, a.domain = {a.center,μ a.center} ∧ a.center ≠ μ a.center ∧ μ (μ a.center) = a.center

def termTwo (g h : F × F) (a b c d : F) :=
  g.1 * h.1 * a + g.1 * h.2 * b + g.2 * h.1 * c + g.2 * h.2 * d

def pairsAt (μ : I → I) (K : Matrix I I F) (q : I → F × F) :=
  Matrix.of fun i j => termTwo (q i) (q j) (K i j) (K i (μ j)) (K (μ i) j) (K (μ i) (μ j))

def changed (v w : F × F) (c : F) := (v.1-c*w.2,v.2-c*w.1)

def mix (μ : I → I) (a : Slip F I) (q : I → F × F) (i : I) :=
  if i = μ a.center then changed (q i) (q a.center) (a.values i) else q i

def totalMix (μ : I → I) (xs : List (Slip F I)) :=
  xs.foldr (mix μ) (fun _ => (1,0))

theorem pairs_grade (z : Graded K₀ χ Bool.not) (y : ∀ i, χ (μ i) = χ i) :
    Graded (pairsAt μ K₀ r₀) χ Bool.not := by
  intro i j b
  by_contra h
  have a : K₀ i j = 0 := Classical.byContradiction (fun g => h (z i j g))
  have f : K₀ i (μ j) = 0 := Classical.byContradiction (fun g => h ((y j).symm.trans (z i _ g)))
  have l : K₀ (μ i) j = 0 :=
    Classical.byContradiction (fun g => h ((z _ j g).trans (congrArg Bool.not (y i))))
  have d : K₀ (μ i) (μ j) = 0 :=
    Classical.byContradiction (fun g => h ((y j).symm.trans ((z _ _ g).trans (congrArg Bool.not (y i)))))
  exact b (by simp [pairsAt,termTwo,a,f,l,d])

theorem same_zero (z : Graded K₀ χ Bool.not) (e : χ i = χ j) : K₀ i j = 0 := by
  by_contra g
  have a := e.trans (z i j g)
  cases v : χ i <;> simp [v] at a

theorem offset_else (h : a.values a.center = 1)
    (v : a.domain = {a.center,μ a.center})
    (u : ∀ k ∉ a.domain, a.values k = 0) (l : i ≠ μ a.center) :
    offset a.center a.values i = 0 := by
  by_cases e : i = a.center
  · simp [offset,e,h,axis]
  simp [offset,u i (by simp [v,e,l]),axis,Ne.symm e]

end

end Fold
end Spin

end NR53.Wedge
