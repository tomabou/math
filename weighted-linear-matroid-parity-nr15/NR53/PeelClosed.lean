import NR53.PeelSlip

/-! Every selected set of whole real pairs contains either both or neither of the two axes of any discarded record. -/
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

def Respects (xs : List (Slip F I)) (Z : List I) :=
  ∀ b ∈ twos xs, ∀ i ∈ b.domain, ∀ j ∈ b.domain, i ∈ Z ↔ j ∈ Z

theorem Ledger.closed_pair (g : Ledger xs α π p s P₀ A₀) (z : α.Closed Z)
    (t : Tiny α.zone) : ∀ i ∈ α.zone, ∀ j ∈ α.zone, i ∈ Z ↔ j ∈ Z := by
  obtain ⟨i,j,w⟩ := t
  obtain ⟨a,b,_,q,_⟩ := g.one_leaf w
  have y : a ∈ Z ↔ b ∈ Z := q.edge z
  rw [← q.zone,Structure.zone]
  rintro i (rfl|rfl) j (rfl|rfl) <;> first | exact Iff.rfl | exact y | exact y.symm

theorem Ledger.respects (g : Ledger xs α π p s P₀ A₀) (z : α.Closed Z) : Respects xs Z := by
  induction g with
  | void | pair => simp [Respects,twos]
  | merge _ _ _ _ _ h k =>
    intro b v
    rw [twos,List.filter_append] at v
    exact (List.mem_append.mp v).elim (fun l => k z.2 _ l) (fun l => h z.1 _ l)
  | raise child _ _ _ _ _ _ _ _ ih =>
    intro a h
    obtain ⟨m,v⟩ := List.mem_filter.mp h
    rcases List.mem_cons.mp m with rfl|q
    · exact child.closed_pair z (of_decide_eq_true v)
    exact ih z _ (List.mem_filter.mpr ⟨q,v⟩)
  | adjust _ _ _ ih => exact ih z

/-! Each genuine discarded record has exactly two distinct supporting axes and covers a complete old pair. -/
theorem Ledger.distinct (g : Ledger xs α π p s P₀ A₀) (b : a ∈ xs) :
    ∃ i j, i ∈ a.domain ∧ j ∈ a.domain ∧ i ≠ j := by
  induction g with
  | void | pair => simp at b
  | merge _ _ _ _ _ x y => exact (List.mem_append.mp b).elim y x
  | raise child _ held _ _ _ _ _ _ u =>
    rcases List.mem_cons.mp b with rfl|l
    · exact child.two_points ⟨_,held⟩
    exact u l
  | adjust _ _ _ x => exact x b

theorem Ledger.complete_pair (g : Ledger xs α π p s P₀ A₀) (b : a ∈ twos xs)
    (z : α.Closed Z) (q : ∀ i, i ∈ Z ↔ i ∈ ({j,k} : Set I))
    (h : i ∈ a.domain) (v : i ∈ Z) : a.domain = {j,k} := by
  have t : a.domain ⊆ {j,k} := fun m u => (q _).mp ((g.respects z a b i h m u).mp v)
  obtain ⟨x,y,l,r,e⟩ := g.distinct (List.mem_filter.mp b).1
  refine Set.Subset.antisymm t ?_
  rw [← pair_fills (t l) (t r) e]
  exact Set.insert_subset l (Set.singleton_subset_iff.mpr r)

theorem part_sum (e : a.domain = {i,j}) (t : i ≠ j) (h : a.center ∈ a.domain) :
    partFee i a + partFee j a = 0 := by
  rw [e] at h
  rcases (show a.center = i ∨ a.center = j from h) with w|w <;> simp [partFee,e,w,t,t.symm]

theorem Ledger.pair_sum (g : Ledger xs α π p s P₀ A₀)
    (z : α.Closed Z) (q : ∀ i, i ∈ Z ↔ i ∈ ({j,k} : Set I)) (v : j ≠ k) :
    posted xs π j + posted xs π k = π j + π k := by
  have r : changeBy (twos xs) j + changeBy (twos xs) k = 0 := by
    let ys := twos xs
    suffices h : ∀ l : List (Slip F I), (∀ b ∈ l, b ∈ ys) →
        changeBy l j + changeBy l k = 0 from h ys (fun _ e => e)
    intro l
    induction l with
    | nil => simp [changeBy]
    | cons a l ih =>
      intro m
      have c := m a (List.mem_cons_self ..)
      have y := ih (fun _ t => m _ (List.mem_cons_of_mem a t))
      have b : partFee j a + partFee k a = 0 := by
        by_cases d : ∃ i ∈ a.domain, i ∈ Z
        · obtain ⟨i,h,u⟩ := d
          exact part_sum (g.complete_pair c z q h u) v (g.under _ (List.mem_filter.mp c).1).1
        have e : j ∉ a.domain := fun t => d ⟨_,t,(q _).mpr (by simp)⟩
        have f : k ∉ a.domain := fun t => d ⟨_,t,(q _).mpr (by simp)⟩
        simp [partFee,e,f]
      simp only [changeBy,List.map_cons,List.sum_cons] at y ⊢
      omega
  unfold posted
  omega

end Fold
end Spin

end NR53.Wedge
