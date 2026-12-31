import NR53.DuoRegion
import NR53.DuoMatrix
import NR53.DuoExtract
import NR53.FoldForest

/-! Rebuild a legal pre-exchange record with prescribed cost at each end of a pair. -/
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

section
variable {R S : Four F}
variable {a₀ b₀ : I}

def slipAt (i j : I) (r l : ℤ) (c : F) : Slip F I := ⟨{i,j},i,r,l,wire i j c⟩

def RoutePair (a₀ b₀ : I) (π s : I → ℤ) (i j : I) (x y : ℤ) (xs : List (Slip F I)) :=
  ∃ β p A₀, Similar (.pair a₀ b₀) β ∧
    Ledger xs β π p s (leaf F π s a₀ {a₀,b₀}) A₀ ∧
    p i = x ∧ p j = y ∧ p b₀ + p a₀ = π b₀ + π a₀

theorem RoutePair.start (F : Type) [Field F] (n : b₀ ≠ a₀) (o : ∀ k, s k % 2 = 1)
    (i j : I) (π : I → ℤ) : RoutePair (F:=F) a₀ b₀ π s i j (π i) (π j) [] :=
  ⟨_,_,_,.refl,.pair n (fun _ _ => rfl) o,rfl,rfl,rfl⟩

theorem RoutePair.turn (r : RoutePair a₀ b₀ π s i j b' w' xs) :
    RoutePair a₀ b₀ π s j i w' b' xs := by
  obtain ⟨_,_,_,g,m,f,h,y⟩ := r
  exact ⟨_,_,_,g,m,h,f,y⟩

theorem wire_allowed {c : F} (n : i ≠ j) (a : s i = s j) (b : c = 0 ∨ p i ≤ p j) :
    Allowed p s i (wire i j c) := by
  intro k u
  by_cases e : k = i
  · subst k;exact ⟨le_refl _,rfl⟩
  have g : k = j := by
    by_contra z
    exact u (wire_off c (by simp [e,z]))
  subst k
  rw [wire_cross n] at u
  exact ⟨b.resolve_left u,a⟩

theorem RoutePair.add {c : F} (r : RoutePair a₀ b₀ π s i j b' w' xs)
    (n : i ≠ j) (v : b₀ ≠ a₀) (z : ({i,j} : Set I) = {a₀,b₀}) (o : ∀ k, s k % 2 = 1)
    (a : s i = s j) (b : c = 0 ∨ b' ≤ w') (t : 0 < l) :
    RoutePair a₀ b₀ π s i j (b'+l) (w'-l) (slipAt i j b' l c::xs) := by
  obtain ⟨β,p,A₀,g,m,f,h,y⟩ := r
  have e : β.zone = {i,j} := g.zone.trans z.symm
  have u : i ∈ β.zone := by rw [e];simp
  have x : i = b₀ ∨ i = a₀ := Or.symm (show i ∈ ({a₀,b₀} : Set I) from
    (show β.zone = {a₀,b₀} from g.zone) ▸ u)
  have d := wire_valid n c
  have l₀ := wire_allowed n a (show c = 0 ∨ p i ≤ p j by rw [f,h];exact b)
  have k := Ledger.raise (A:=hollow F I) (h:=d) m t u l₀
    (fun _ _ e => (e rfl).elim) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (by rw [e]; exact fun _ => wire_off c)
    (by rw [g.zone,Structure.zone]; exact install_pair o v d y x)
  rw [e,f,pair_fixed d x (show (hollow F I).val = 0 from rfl)] at k
  exact ⟨_,_,_,g.raise_pair,k,by simp [stretch,f],by simp [stretch,h,n],
    (balanced v x l p).trans y⟩

/-! Six positive stretches realize any determinant-one change of coordinates and any prescribed net price displacement. -/
section
variable {r₀ r₁ u₀ : ℤ}

def gap (x y z : ℤ) := max (x-y) (y-x) + max 0 (-z) + 1

def six (i j : I) (x y z : ℤ) (R : Four F) : List (Slip F I) :=
  let l := gap x y z
  [slipAt i j (x-l) (l+z) 0,
   slipAt j i (y-l) (l+l) R.2.2,
   slipAt i j (x-l) (l+l) R.2.1,
   slipAt j i (y-l) (l+l) R.1.2,
   slipAt i j (x-l) (l+l) R.1.1,
   slipAt j i y l 0]

theorem six_product (e : i ≠ j) (x y z : ℤ) (R : Four F) :
    matrixTwo i j (six i j x y z R) = composeFour R := by
  simp only [six,slipAt,matrixTwo,nextTwo,↓reduceIte,ite_eq_right e.symm,
    wire_cross e,wire_cross e.symm,composeFour]
  simp [upper,lower]

theorem six_cost (o : ∀ k, s k % 2 = 1) (d : b₀ ≠ a₀) (e : i ≠ j)
    (z : ({i,j} : Set I) = {a₀,b₀}) (v : s i = s j) (π : I → ℤ) (u₀ : ℤ) (R : Four F) :
    RoutePair a₀ b₀ π s i j (π i+u₀) (π j-u₀) (six i j (π i) (π j) u₀ R) := by
  let l := gap (π i) (π j) u₀
  have g : 0 < l ∧ 0 < l+u₀ ∧ π i-l ≤ π j+l ∧ π j-l ≤ π i+l := by
    dsimp [l,gap]
    omega
  have f := add_pos g.1 g.1
  have z' := (Set.pair_comm j i).trans z
  have x := (RoutePair.start F d o j i π).add (c:=0) e.symm d z' o v.symm (.inl rfl) g.1
  have y := x.turn.add (c:=R.1.1) e d z o v (.inr g.2.2.1) f
  rw [show π i-l+(l+l) = π i+l by omega,show π j+l-(l+l) = π j-l by omega] at y
  have t := y.turn.add (c:=R.1.2) e.symm d z' o v.symm (.inr g.2.2.2) f
  rw [show π j-l+(l+l) = π j+l by omega,show π i+l-(l+l) = π i-l by omega] at t
  have a := t.turn.add (c:=R.2.1) e d z o v (.inr g.2.2.1) f
  rw [show π i-l+(l+l) = π i+l by omega,show π j+l-(l+l) = π j-l by omega] at a
  have b := a.turn.add (c:=R.2.2) e.symm d z' o v.symm (.inr g.2.2.2) f
  rw [show π j-l+(l+l) = π j+l by omega,show π i+l-(l+l) = π i-l by omega] at b
  have k := b.turn.add (c:=0) e d z o v (.inl rfl) g.2.1
  rw [show π i-l+(l+u₀) = π i+u₀ by omega,show π j+l-(l+u₀) = π j-u₀ by omega] at k
  exact k

end

end

/-! The displacement recorded below each shear reconstructs its starting cost, even under retunings. -/
section

def shift (i : I) : List (Slip F I) → ℤ
  | [] => 0
  | a::xs => shift i xs + if a.center = i then a.width else -a.width

def faithful (π : I → ℤ) : List (Slip F I) → Prop
  | [] => True
  | a::xs => a.bottom = π a.center + shift a.center xs ∧ faithful π xs

omit [Fintype I] in
theorem faithful.move (v : faithful π xs) (e : ∀ k ∈ L, π k = π' k) (u : Under L xs) :
    faithful π' xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    have b := u a (List.mem_cons_self ..)
    rw [faithful] at v ⊢
    rw [← e a.center (b.2 b.1)]
    exact ⟨v.1,ih v.2 (fun b t => u b (List.mem_cons_of_mem a t))⟩

omit [Fintype I] in
theorem shift_stretch (i j : I) (l : ℤ) (p : I → ℤ) :
    stretch p j l i = p i + if j = i then l else -l := by
  unfold stretch
  split <;> ring

def SingleZone (L : Set I) (xs : List (Slip F I)) :=
  ∀ y ∈ xs, y.domain = L

theorem Ledger.increments (g : Ledger xs α π p s P₀ A₀) (z : SingleZone α.zone xs) :
    (∀ i ∈ α.zone, p i = π i + shift i xs) ∧ faithful π xs := by
  induction g with
  | void => exact ⟨by simp [Structure.zone],trivial⟩
  | pair _ e => exact ⟨fun i t => by rw [e i t,shift,add_zero],trivial⟩
  | @merge xs ys α β π p s P₀ P₁ A₀ A₁ a b d u v x y =>
    have r : ys++xs = [] := by
      by_contra h
      obtain ⟨a₀,h₀⟩ := List.exists_mem_of_ne_nil _ h
      exact strict_both a.under b.under d u v h₀ (z _ h₀)
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp r
    exact ⟨fun i e => (show i ∈ α.zone ∨ i ∈ β.zone from e).elim
      ((x (by simp [SingleZone])).1 i) ((y (by simp [SingleZone])).1 i),trivial⟩
  | @raise xs α π p s P₀ A₀ l j v h A child pos held allow legal off cross small all x =>
    have b := x (fun u r => z u (List.mem_cons_of_mem _ r))
    refine ⟨fun i t => ?_,b.1 _ held,b.2⟩
    simp only [shift_stretch,b.1 i t,shift,add_assoc]
  | adjust a _ v x =>
    obtain ⟨b,q⟩ := x z
    exact ⟨fun i t => by rw [← (v i t).2.1,b i t,(v i t).1],
      q.move (fun i h => (v i h).1) a.under⟩

end

/-! Compute both starting prices and the total displacement using only saved scalar data. -/
section

def firstCost (a : Slip F I) (xs : List (Slip F I)) := a.bottom-shift a.center xs

omit [Fintype I] in
theorem firstCost_eq (h : faithful π (a::xs)) : firstCost a xs = π a.center := by
  rw [faithful] at h
  rw [firstCost,h.1,add_sub_cancel_right]

omit [Fintype I] in
theorem balanced_shift (g : i ≠ j) (e : Under {i,j} xs) :
    shift i xs + shift j xs = 0 := by
  induction xs with
  | nil => simp [shift]
  | cons a xs h =>
    have m := h (fun b r => e b (List.mem_cons_of_mem a r))
    obtain ⟨u,v⟩ := e a (List.mem_cons_self ..)
    have d : a.center = i ∨ a.center = j := v u
    rw [shift,shift]
    rcases d with d|d <;> simp only [d,↓reduceIte,ite_eq_right g,ite_eq_right g.symm] <;> omega

theorem Ledger.both_prices (g : Ledger (a::b::xs) α π p s P₀ A₀)
    (e : a.center ≠ b.center) (z : α.zone = {a.center,b.center}) :
    firstCost a (b::xs) = π a.center ∧ firstCost b xs = π b.center ∧
    p a.center = π a.center + shift a.center (a::b::xs) ∧
    p b.center = π b.center - shift a.center (a::b::xs) := by
  have y := g.increments (g.pair_all z).1
  have t := balanced_shift e (xs:=a::b::xs) (by rw [← z];exact g.under)
  have q := y.2
  rw [faithful] at q
  refine ⟨firstCost_eq y.2,firstCost_eq q.2,
    y.1 _ (by rw [z];simp),?_⟩
  rw [y.1 _ (by rw [z];simp)]
  omega

end

/-! Collapse a two-axis branch to six records, keeping its entire operator and the leaf response with its original orientation. -/
section
variable {R S : Four F}
variable {a₀ b₀ : I}
variable {r₀ r₁ u₀ : ℤ}
variable [DecidableEq F]

section

def rewriteTwo (a b : Slip F I) (xs : List (Slip F I)) :=
  six a.center b.center (firstCost a (b::xs)) (firstCost b xs) (shift a.center (a::b::xs))
    (factors (matrixTwo a.center b.center (a::b::xs)))

omit [Fintype I] in
theorem same_side (z : ({i,j} : Set I) = {a₀,b₀}) (e : i ≠ j) (t : s a₀ = s b₀) :
    s i = s j := by
  rcases pair_cases (show i ∈ ({a₀,b₀} : Set I) by rw [← z];simp)
    (show j ∈ ({a₀,b₀} : Set I) by rw [← z];simp) e with ⟨g,k⟩|⟨g,k⟩
  · rw [g,k,t]
  rw [g,k,t]

theorem Ledger.refactor (g : Ledger (a::b::xs) α π p s P₀ A₀)
    (e : a.center ≠ b.center) (z : α.zone = {a.center,b.center})
    (o : ∀ i, s i % 2 = 1) (f : α.uniform s) :
    ∃ β, Similar α β ∧ Ledger (rewriteTwo a b xs) β π p s P₀ A₀ := by
  obtain ⟨a₀,b₀,d,l,rfl⟩ := g.one_leaf z
  have u : ({a.center,b.center} : Set I) = {a₀,b₀} := z.symm.trans l.zone.symm
  have t := same_side u e (show s a₀ = s b₀ from l.flat f)
  obtain ⟨q,q',x,y⟩ := g.both_prices e z
  let R := matrixTwo a.center b.center (a::b::xs)
  let Δ := shift a.center (a::b::xs)
  obtain ⟨β,p',A₁,b₁,m,r,r',_⟩ := six_cost o d e u t π Δ (factors R)
  have j : β.zone = {a.center,b.center} := b₁.zone.trans u.symm
  have v := m.acts e j
  rw [six_product e,factors_ok R (matrix_det ..)] at v
  have a' := v.unique (g.acts e z)
  subst A₁
  refine ⟨_,l.trans b₁,?_⟩
  rw [rewriteTwo,q,q']
  refine m.adjust o ?_
  rw [j]
  intro k k₀
  rcases (show k = a.center ∨ k = b.center from k₀) with rfl|rfl
  · exact ⟨rfl,r.trans x.symm,rfl⟩
  exact ⟨rfl,r'.trans y.symm,rfl⟩

end

/-! A streaming reduction. A rewrite reads at most six previous records and preserves the incoming top center. -/
section

def Fits (a b : Slip F I) (ys : List (Slip F I)) :=
  5 ≤ ys.length ∧ a.center ≠ b.center ∧ a.domain = {a.center,b.center} ∧
    b.domain = a.domain ∧ SingleZone a.domain (ys.take 5)

def spliceTwo (a : Slip F I) : List (Slip F I) → List (Slip F I)
  | [] => [a]
  | b::ys =>
      if Fits a b ys then rewriteTwo a b (ys.take 5) ++ (ys.drop 5) else a::b::ys

def short : List (Slip F I) → List (Slip F I)
  | [] => []
  | a::xs => spliceTwo a (short xs)

omit [Fintype I] in
theorem short_top (a : Slip F I) (xs : List (Slip F I)) :
    ∃ b ys, short (a::xs) = b::ys ∧ b.center = a.center ∧ b.domain = a.domain := by
  rw [short]
  cases short xs with
  | nil => exact ⟨_,_,rfl,rfl,rfl⟩
  | cons b ys =>
    rw [spliceTwo]
    split
    next t => exact ⟨_,_,rfl,rfl,t.2.2.1.symm⟩
    exact ⟨_,_,rfl,rfl,rfl⟩

omit [Fintype I] in
theorem short_under (g : Under L xs) : Under L (short xs) := by
  induction xs with
  | nil => exact g
  | cons a xs ih =>
    have u := g a (List.mem_cons_self ..)
    have x := ih (fun b y => g _ (List.mem_cons_of_mem _ y))
    rw [short]
    cases t : short xs with
    | nil => simpa [spliceTwo,Under] using u
    | cons b ys =>
      rw [t] at x
      rw [spliceTwo]
      split
      next e =>
        have v : ({a.center,b.center} : Set I) ⊆ L := e.2.2.1 ▸ u.2
        intro d h
        rcases List.mem_append.mp h with s|s
        · have f : ({b.center,a.center} : Set I) ⊆ L := (Set.pair_comm _ _).symm ▸ v
          simp only [rewriteTwo,six,List.mem_cons,List.not_mem_nil,or_false] at s
          rcases s with rfl|rfl|rfl|rfl|rfl|rfl <;>
            exact ⟨by simp [slipAt],by first | exact v | exact f⟩
        exact x d (List.mem_cons_of_mem b (List.mem_of_mem_drop s))
      intro d h
      rcases List.mem_cons.mp h with rfl|y
      · exact u
      exact x _ y

omit [Fintype I] in
theorem short_cost (a : Slip F I) (xs : List (Slip F I)) :
    (short (a::xs)).length ≤ (short xs).length+1 := by
  rw [short]
  cases short xs with
  | nil => exact le_refl _
  | cons b ys =>
    rw [spliceTwo]
    split
    next e =>
      rw [List.length_append,List.length_drop,List.length_cons,
        show (rewriteTwo a b (ys.take 5)).length = 6 from rfl]
      have := e.1
      omega
    exact le_refl _

end

end

end Fold
end Spin

end NR53.Wedge
