import NR53.StreakChain
import NR53.BandsTree
import NR53.DuoBound

/-! Each current root keeps a reserve of three to five records. Branching pays for an additional parent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
open Spin.Fold
variable {xs ys zs : List (Slip F (Fin n))}
variable {γ : Fin n → Bool}
open Packing

def axes (L : Set (Fin n)) := univ.filter (fun i => i ∈ L)

@[simp] theorem axes_mem : i ∈ axes L ↔ i ∈ L := by simp [axes]

def reserve (γ : Fin n → Bool) (h : Fin n → Pile F) (i : Fin n) : ℕ :=
  if (h i).2.1 = 0 then 5 else if γ i then 4 else 3

def quota (γ : Fin n → Bool) (h : Fin n → Pile F) (S : Set (Fin n)) :=
  ∑ i ∈ (axes S), reserve γ h i

def extent (L : Set (Fin n)) := (axes L).card

theorem extent_le (S : Set (Fin n)) : extent S ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem quota_lo (γ : Fin n → Bool) (h : Fin n → Pile F) (S : Set (Fin n)) :
    3 * extent S ≤ quota γ h S := by
  have a (i) (_ : i ∈ (axes S)) : 3 ≤ reserve γ h i := by
    unfold reserve; split_ifs <;> omega
  simpa [quota,extent,mul_comm] using sum_le_sum a

theorem quota_hi (γ : Fin n → Bool) (h : Fin n → Pile F) (S : Set (Fin n)) :
    quota γ h S ≤ 5 * extent S := by
  have a (i) (_ : i ∈ (axes S)) : reserve γ h i ≤ 5 := by
    unfold reserve; split_ifs <;> omega
  simpa [quota,extent,mul_comm] using sum_le_sum a

theorem quota_many (m : j ∈ S) (u : S ≠ {j}) (γ : Fin n → Bool) (h : Fin n → Pile F) :
    6 ≤ quota γ h S := by
  have y : 1 < extent S := by
    apply one_lt_card.mpr
    obtain ⟨k,b,g⟩ : ∃ k ∈ S, j ≠ k := by
      by_contra! v
      exact u (Set.Subset.antisymm (fun k g => (v k g).symm) (Set.singleton_subset_iff.mpr m))
    exact ⟨_,(axes_mem).mpr m,_,(axes_mem).mpr b,g⟩
  have := quota_lo γ h S
  omega

theorem quota_one (γ : Fin n → Bool) (h : Fin n → Pile F) (i : Fin n) :
    quota γ h {i} = reserve γ h i := by
  have a : axes ({i} : Set (Fin n)) = {i} := by ext;simp
  rw [quota,a,sum_singleton]

theorem quota_take (v : j ∈ S) (γ : Fin n → Bool) (h : Fin n → Pile F) :
    quota γ h S = quota γ h (S \ {j}) + reserve γ h j := by
  have e : axes (S \ {j}) = (axes S).erase j := by ext; simp [and_comm]
  rw [quota,quota,e,sum_erase_add _ _ ((axes_mem).mpr v)]

theorem extent_take (v : j ∈ S) (a : Fin n → Fin n) :
    extent (a ⁻¹' S) = extent (a ⁻¹' (S \ {j})) + extent (part a j) := by
  have d : Disjoint (axes (a ⁻¹' (S \ {j}))) (axes (part a j)) := by
    exact Finset.disjoint_left.mpr (fun _ g y => (axes_mem.mp g).2 ((axes_mem (L:=part a j)).mp y))
  have g : axes (a ⁻¹' S) = (axes (a ⁻¹' (S \ {j}))) ∪ (axes (part a j)) := by
    ext i
    rw [axes_mem,mem_union,axes_mem,axes_mem]
    by_cases w : a i = j <;> simp [part,w,v]
  unfold extent
  rw [g,card_union_of_disjoint d]

/-! Transport the priority order along a pop. A unique broad child keeps its center or changes from the row side to the column side. -/
namespace AtHead
variable (m : AtHead z a p h S j d t)
variable (r₀ : d.Inside s j (part a j) P)
variable (tr : Bands.Tree γ h (part a j) j)

include m r₀

theorem cover : d.pin ⁻¹' centers d.pin (part a j) = part a j :=
  Set.ext fun i => ⟨fun e => r₀.subset _ e rfl,r₀.child i⟩

theorem marked (w : k ∈ centers d.pin (part a j)) :
    childAt h (part a j) k = part d.pin k := by
  ext i
  refine ⟨fun e => Fin.ext ((m.points.head _ e.1).symm.trans e.2),fun e => ?_⟩
  have b := r₀.subset k w e
  exact ⟨b,(m.points.head _ b).trans (congrArg Fin.val e)⟩

include tr
theorem descendant (w : k ∈ centers d.pin (part a j)) :
    Bands.Tree γ d.old (part d.pin k) k := by
  have e := m.marked r₀ w
  have t := tr.down (k:=k) (by rw [e];exact ⟨k,w.2⟩) m.points.exists_at
  rw [e] at t
  apply t.change
  intro i b
  have r := m.points.from_old _ (r₀.subset k w b)
  exact .inr ⟨r.len.symm,r.height.symm,fun j e => (r.cells j (by rw [r.height];exact e)).symm⟩

theorem unary_link (w : centers d.pin (part a j) = {k}) (b : IndexStack.wide k (part a j)) :
    Bands.linked γ k j := by
  have v : k ∈ centers d.pin (part a j) := by rw [w];simp
  have e := m.marked r₀ v
  have q := m.cover r₀
  rw [w] at q
  rw [show part d.pin k = part a j from q] at e
  cases tr with
  | flat _ _ l => exact ((m.points.exists_at _ m.fixed).ne (l _ m.fixed).symm).elim
  | more _ _ _ _ _ x =>
    exact x k (by rw [e];exact b) (by rw [e];exact fun _ y _ => y)

end AtHead

/-! On a narrow branch every stored domain equals the whole branch. The six-entry bound therefore applies to the entire compressed list. -/
def ample (xs : List (Slip F (Fin n))) :=
  ∀ z ∈ xs, ∃ i ∈ z.domain, i ≠ z.center

theorem whole_two (f : Under L xs) (g : ample xs) (v : k ∈ L) (u : ¬IndexStack.wide k L) :
    SingleZone L xs := by
  intro a b
  obtain ⟨x,y⟩ := f a b
  obtain ⟨i,h,d⟩ := g a b
  have p : a.center = k ∨ i = k := by
    by_contra! r
    exact u ⟨a.center,i,y x,y h,r.1,r.2,d.symm⟩
  have w : k ∈ a.domain := p.elim (fun e => e ▸ x) (fun e => e ▸ h)
  refine Set.Subset.antisymm y ?_
  intro c m
  by_contra z
  have e : c ≠ k := fun a => z (a.symm ▸ w)
  rcases p with rfl|rfl
  · exact u ⟨i,c,y h,m,d,e,fun p => z (p ▸ h)⟩
  exact u ⟨a.center,c,y x,m,d.symm,e,fun p => z (p ▸ x)⟩

theorem folded_zone (m : SingleZone L xs) : SingleZone L (Fold.fold xs) := by
  induction xs with
  | nil => exact m
  | cons a xs ih =>
    have f := ih m.tail
    have e := m a (List.mem_cons_self ..)
    rw [Fold.fold]
    cases q : Fold.fold xs with
    | nil => simp [Fold.insert,SingleZone,e]
    | cons b ys =>
      rw [q] at f
      rw [Fold.insert]
      split
      · intro c g
        rcases List.mem_cons.mp g with rfl|g
        · exact f b (List.mem_cons_self ..)
        exact f.tail c g
      intro c g
      rcases List.mem_cons.mp g with rfl|g
      · exact e
      exact f _ g

def sizeTwo (xs : List (Slip F (Fin n))) := (Fold.short (Fold.fold xs)).length

theorem small_six (f : Under L xs) (g : ample xs) (v : k ∈ L) (u : ¬IndexStack.wide k L)
    (w : ∃ i ∈ L, i ≠ k) : sizeTwo xs ≤ 6 := by
  obtain ⟨i,y,d⟩ := w
  have t : L = {k,i} := by
    ext j
    constructor
    · intro h
      exact or_iff_not_imp_left.mpr (fun n => by_contra fun e => u ⟨j,i,h,y,n,d,e⟩)
    rintro (h|h)
    · exact (show j = k from h).symm ▸ v
    exact (show j = i from h).symm ▸ y
  have q := folded_zone (whole_two f g v u)
  exact short_six (i:=k) (j:=i) (by rw [← t];exact q) (by rw [← t];exact Fold.below f)
    (folded_firm xs)

theorem sizeTwo_join {b c : Slip F (Fin n)} {ys : List (Slip F (Fin n))}
    (h : Fold.fold xs = c::ys) (e : Joins b c) :
    sizeTwo (b::xs) = sizeTwo xs := by
  rw [sizeTwo,sizeTwo,Fold.fold,h,Fold.insert,ite_eq_left e,Fold.short,Fold.short]
  cases Fold.short ys with
  | nil => rfl
  | cons d zs =>
    have f : Fits (Fold.joined b c) d zs ↔ Fits c d zs := Iff.rfl
    simp only [spliceTwo,f]
    split
    · rw [List.length_append,List.length_append]
      rfl
    rfl

theorem sizeTwo_add (b : Slip F (Fin n)) (xs : List (Slip F (Fin n))) :
    sizeTwo (b::xs) ≤ sizeTwo xs + 1 := by
  cases e : Fold.fold xs with
  | nil => rw [sizeTwo,sizeTwo,Fold.fold,e]; exact le_refl _
  | cons c ys =>
    by_cases t : Joins b c
    · rw [sizeTwo_join e t];omega
    rw [sizeTwo,sizeTwo,Fold.fold,e,Fold.insert,ite_eq_right t]
    exact Fold.short_cost _ _

/-! Unary and branching cases of the bound on the number of records after both folds. -/
namespace AtHead
variable (m : AtHead z a p h S j d t)
variable (r₀ : d.Inside s j (part a j) P)
variable (tr : Bands.Tree γ h (part a j) j)

include m r₀ tr

theorem trade (o : ∃ i ∈ part a j, i ≠ j)
    (y : Under (part a j) (flag a j d t::xs)) (l : ample (flag a j d t::xs))
    (w : Exposes d.pin (centers d.pin (part a j)) d.old xs)
    (c : sizeTwo xs + quota γ d.old (centers d.pin (part a j)) ≤ 10*extent (part a j)) :
    sizeTwo (flag a j d t::xs) + reserve γ h j ≤ 10*extent (part a j) := by
  have u := sizeTwo_add (flag a j d t) xs
  have v : reserve γ h j ≤ 4 := by
    rw [reserve,ite_eq_right (m.points.exists_at j m.fixed).ne']
    split <;> omega
  let k := d.pin j
  have g : k ∈ centers d.pin (part a j) := r₀.child _ m.fixed
  by_cases e : centers d.pin (part a j) = {k}
  · rw [e,quota_one] at c
    by_cases b : IndexStack.wide k (part a j)
    · by_cases f : (d.old k).2.1 = 0
      · rw [reserve,ite_eq_left f] at c
        omega
      rcases m.unary_link r₀ tr e b with a₀|⟨g₀,w₀⟩
      · have d₀ : part d.pin k = part a j := by
          have h := m.cover r₀
          rw [e] at h
          exact h
        obtain ⟨c₀,ys,y₀,b₀,g₀⟩ := w k e g.2 (Nat.pos_of_ne_zero f)
        have i : Joins (flag a j d t) c₀ :=
          ⟨a₀.symm.trans b₀.symm,d₀.symm.trans g₀.symm⟩
        rw [sizeTwo_join y₀ i]
        rw [reserve,ite_eq_right f,a₀] at c
        rw [reserve,ite_eq_right (m.points.exists_at j m.fixed).ne']
        exact c
      rw [reserve,ite_eq_right f,ite_eq_left g₀] at c
      rw [reserve,ite_eq_right (m.points.exists_at j m.fixed).ne',w₀]
      simp only [Bool.false_eq_true,ite_false]
      omega
    have p : 1 ≤ extent (part a j) :=
      card_pos.mpr ⟨j,axes_mem.mpr m.fixed⟩
    have s : ∃ i ∈ part a j, i ≠ k := by
      by_cases h : j = k
      · rw [← h];exact o
      exact ⟨_,m.fixed,h⟩
    have := small_six y l g.1 b s
    omega
  have := quota_many g e γ d.old
  omega

end AtHead

end NR53.Phys.Reader.Collect
