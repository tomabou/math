import Rank2.Internal.PrimeContract

/-! Elementary graph lemmas used in the Naji argument. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E F : V → V → Prop} {S T : Set V} {v w i j : V}

theorem Prime.finite (h : Prime E) : Finite V :=
  Nat.finite_of_card_ne_zero (by have := h.large; omega)

theorem Prime.swap (h : Prime E) (i j : V) : E i j ↔ E j i := ⟨h.symm, h.symm⟩

theorem Prime.ne (h : Prime E) (e : E i j) : i ≠ j :=
  fun eq => h.irref j (eq ▸ e)

theorem Rectangle.factor (r : Rectangle E S T) :
    ∃ x y : V → Prop, ∀ i ∈ S, ∀ j ∈ T, E i j ↔ x i ∧ y j := by
  by_cases h : ∃ i ∈ S, ∃ j ∈ T, E i j
  · obtain ⟨i,hi,j,hj,e⟩ := h
    exact ⟨(E · j),E i,r i hi j hj e⟩
  · push Not at h
    exact ⟨fun _ => False,fun _ => False,fun i hi j hj => iff_of_false (h i hi j hj) And.left⟩

theorem Rectangle.of_factor (x y : V → Prop)
    (r : ∀ i ∈ S, ∀ j ∈ T, E i j ↔ x i ∧ y j) : Rectangle E S T := by
  intro i hi j hj e k hk l hl
  rw [r i hi j hj] at e
  rw [r k hk l hl, r k hk j hj, r i hi l hl]
  exact ⟨fun h => ⟨⟨h.1,e.2⟩,⟨e.1,h.2⟩⟩,fun h => ⟨h.1.1,h.2.2⟩⟩

theorem Rectangle.transpose (p : ∀ i j, E i j ↔ E j i) (r : Rectangle E S T) :
    Rectangle E T S := by
  intro i hi j hj e k hk l hl
  rw [p k l, r j hj i hi ((p _ _).mp e) l hl k hk, p l i,p j k,and_comm]

theorem Rectangle.mono (r : Rectangle E S T) {A B : Set V} (h : A ⊆ S) (k : B ⊆ T) :
    Rectangle E A B := by
  intro i hi j hj e x hx y hy
  exact r i (h hi) j (k hj) e x (h hx) y (k hy)

theorem Rectangle.pair (r : Rectangle E {v,w} T) {x y : V} (hx : x ∈ T)
    (hy : y ∈ T) (e : E v x) (f : E w y) : E v y ∧ E w x := by
  have h := (r v (by simp) x hx e w (by simp) y hy).mp f
  exact h.symm

theorem Rectangle.of_pair (h : ∀ x ∈ T, ∀ y ∈ T, E v x → E w y → E v y ∧ E w x) :
    Rectangle E {v,w} T := by
  intro i hi j hj e k hk l hl
  simp only [mem_insert_iff,mem_singleton_iff] at hi hk
  rcases hi with rfl|rfl <;> rcases hk with rfl|rfl
  · exact (and_iff_right e).symm
  · have hh := h j hj l hl e
    have hi := h l hl j hj
    tauto
  · have hh := h l hl j hj
    have hi := h j hj l hl
    tauto
  · exact (and_iff_right e).symm

theorem Prime.no_split (h : Prime E) (hs : 2 ≤ S.ncard) (ht : S.ncard + 2 ≤ Nat.card V)
    (r : Rectangle E S Sᶜ) : False := by
  have := h.finite
  rcases h.simple S r with k|k
  · have := ncard_le_one_iff_subsingleton.mpr k; omega
  · have := ncard_le_one_iff_subsingleton.mpr k
    have := ncard_compl_add_ncard S
    omega

theorem Prime.no_pair (h : Prime E) (e : v ≠ w) : ¬Rectangle E {v,w} {v,w}ᶜ :=
  h.no_split (by rw [ncard_pair e]) (by rw [ncard_pair e]; have := h.large; omega)

theorem Prime.other (h : Prime E) (v w : V) (hv : v ≠ w) :
    ∃ x, x ≠ v ∧ x ≠ w ∧ E v x := by
  by_contra! er
  apply h.no_pair hv
  apply Rectangle.of_pair
  intro x hx y hy e
  simp at hx
  exact (er x hx.1 hx.2 e).elim

theorem Prime.has (h : Prime E) (v : V) : ∃ w, E v w := by
  have := h.finite
  obtain ⟨w,-,hw⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (s := ({v} : Set V)) (t := univ)
    (by rw [ncard_singleton,ncard_univ]; have := h.large; omega)
  obtain ⟨x,-,-,e⟩ := h.other v w (Ne.symm hw)
  exact ⟨x,e⟩

theorem Prime.saturated (h : Prime E) (v a b : V) (ha : v ≠ a) (hb : v ≠ b)
    (r : ∀ i, E v i → i = a ∨ i = b) : a ≠ b ∧ E v a ∧ E v b := by
  obtain ⟨x,-,hxa,e⟩ := h.other v a ha
  obtain ⟨y,-,hyb,f⟩ := h.other v b hb
  have ex := (r x e).resolve_left hxa
  have ey := (r y f).resolve_right hyb
  subst x y
  exact ⟨hyb,f,e⟩

theorem Prime.twin (h : Prime E) (hv : v ≠ w)
    (r : ∀ i, i ≠ v → i ≠ w → (E v i ↔ E w i)) : False := by
  apply h.no_pair hv
  apply Rectangle.of_pair
  intro x hx y hy e f
  simp at hx hy
  exact ⟨(r y hy.1 hy.2).mpr f, (r x hx.1 hx.2).mp e⟩

def flip (E : V → V → Prop) (v i j : V) : Prop :=
  ¬(E i j ↔ (i ≠ j ∧ E v i ∧ E v j))

theorem flip_swap (h : ∀ i j, E i j ↔ E j i) (v i j : V) :
    flip E v i j ↔ flip E v j i := by
  unfold flip
  rw [h i j, ne_comm (a := i), and_comm (a := E v i)]

@[simp]
theorem flip_twice (E : V → V → Prop) (v : V) (hv : ¬E v v) :
    flip (flip E v) v = E := by
  funext i j
  simp only [flip,hv,false_and,and_false,iff_false,not_not]
  exact propext (by tauto)

theorem Rectangle.flip_left (r : Rectangle E S T) (hv : v ∈ S) (hd : Disjoint S T) :
    Rectangle (flip E v) S T := by
  obtain ⟨x,y,f⟩ := r.factor
  apply Rectangle.of_factor (fun i => ¬(x i ↔ (E v i ∧ x v))) y
  intro i hi j hj
  have h : i ≠ j := fun e => disjoint_left.mp hd (e ▸ hi) hj
  rw [flip, f i hi j hj, f v hv j hj]
  tauto

theorem Prime.flip (h : Prime E) (v : V) : Prime (Naji.flip E v) := by
  refine ⟨fun {i j} => (flip_swap h.swap v i j).mp,?_,h.large,?_⟩
  · intro i
    simp [Naji.flip,h.irref]
  intro S r
  by_cases hv : v ∈ S
  · have q := r.flip_left hv disjoint_compl_right
    rw [flip_twice E v (h.irref v)] at q
    exact h.simple S q
  · have q := (r.transpose (flip_swap h.swap v)).flip_left
      (show v ∈ Sᶜ from hv) disjoint_compl_left
    rw [flip_twice E v (h.irref v)] at q
    exact h.simple S (q.transpose h.swap)

theorem flip_pivot (h : Prime E) (v x : V) : flip E v v x ↔ E v x := by
  simp [flip,h.irref]

theorem flip_far (h : ¬ E v i) (j : V) : flip E v i j ↔ E i j := by
  simp [flip,h]

theorem flip_on (e : E v i) (f : E v j) (hne : i ≠ j) : flip E v i j ↔ ¬E i j := by
  simp [flip,e,f,hne]

inductive Via (E : V → V → Prop) : (V → V → Prop) → Prop where
  | refl : Via E E
  | step {F : V → V → Prop} : Via E F → (v : V) → Via E (flip F v)

theorem Via.trans {G : V → V → Prop} (a : Via E F) (b : Via F G) : Via E G := by
  induction b with
  | refl => exact a
  | step _ v ih => exact ih.step v

theorem Via.prime (a : Via E F) (h : Prime E) : Prime F := by
  induction a with
  | refl => exact h
  | step _ v ih => exact ih.flip v

theorem Via.rev (a : Via E F) (h : Prime E) : Via F E := by
  induction a with
  | refl => exact .refl
  | @step F q v ih =>
    have hl : Via (flip F v) (flip (flip F v) v) := Via.refl.step _
    rw [flip_twice F v ((q.prime h).irref v)] at hl
    exact hl.trans ih

abbrev Rest (v : V) := {i : V // i ≠ v}
def drop {B : Type} (f : V → V → B) (v : V) (i j : Rest v) : B := f i j

theorem card_rest [Finite V] (v : V) : Nat.card (Rest v) + 1 = Nat.card V := by
  change ({v}ᶜ : Set V).ncard + 1 = Nat.card V
  simpa only [ncard_singleton] using ncard_compl_add_ncard ({v} : Set V)

end Rank2.Internal.Naji
