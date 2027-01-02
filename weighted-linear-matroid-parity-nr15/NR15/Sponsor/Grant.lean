import NR15.Sponsor.Gather

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Sponsor

open NR53 NR15.Run NR15.WP NR15.WP.Union Finset
variable {F X Y Z : Type} [Field F] [DecidableEq F]
  {n h i j k m l t u v r s : ℕ} {S H U V : Finset ℕ} {x : X}
  {w p q d f g : Mem ℕ} {e : ℕ → ℕ → ℕ} {a : Mem Bool}
  {b c : Pin}
variable {D : SetUp S H w e n h t a} {C : Cache S H w e n h t p b}
variable {lo hi M : ℕ} {O : Finset ℕ}

theorem load_mono (v : U ⊆ S) : load U w ≤ load S w := sum_le_sum_of_subset v

theorem load_const (v : ∀ i ∈ S, w i ≤ n) : load S w ≤ S.card*n :=
  le_trans (sum_le_sum v) (le_of_eq (by rw [sum_const,smul_eq_mul]))

theorem load_marked (v : U ⊆ S) (u : ∀ i ∈ U, g i = w i) :
    load S (marked g U) = load U w := by
  unfold load;rw [← sum_subset v (show ∀ i ∈ S, i ∉ U → marked g U i = 0 from
    fun _ _ x => ite_eq_right x)]
  exact sum_congr rfl (fun j z => (ite_eq_left z).trans (u j z))

/-- O consists of the unresolved columns before this batch. -/
structure Window (S O : Finset ℕ) (w g : Mem ℕ) (n lo hi : ℕ) : Prop where
  sub : O ⊆ S
  within : S ⊆ Ico lo hi
  offer : ∀ i ∈ Ico lo hi, g i = marked w O i
  order : lo ≤ hi
  stop : hi ≤ n
  cut : ∀ i ∈ S, w i ≤ 4*n

theorem Window.gives (W : Window S O w g n lo hi) (y : i ∈ O) : g i = w i := by
  rw [W.offer _ (W.within (W.sub y)),marked,ite_eq_left y]

theorem Window.grant (W : Window S O w g n lo hi) : load (Ico lo hi) g = load O w :=
  (sum_congr rfl W.offer).trans (load_marked (W.sub.trans W.within) (fun _ _ => rfl))

def fuel (n : ℕ) := 4*n + 8*n*n

structure Grant (S : Finset ℕ) (w : Mem ℕ) (e : ℕ → ℕ → ℕ)
    (O : Finset ℕ) (t : ℕ) (p : Mem ℕ) (M : ℕ) : Prop where
  trail : Trail S w e t p
  limit : Limit S w t p
  cells : load S (want w t p) ≤ S.card + 2*M
  budget : ∀ {d U V}, U ⊆ O → Future S w e t p d U V → load U w ≤ t*load S d

theorem SetUp.granted (D : SetUp S H w e n h t a) (W : Window S O w g n lo hi)
    (r : load O w ≤ t*(2*M)) :
    ∃ q c k, March hi (step w e t a h g) (lo,blank,clear,g lo) (hi,q,c,g hi) k ∧
      k ≤ fuel n ∧ k ≤ 3*(hi-lo) + 4*M ∧ Grant S w e O t q M := by
  have x : Fit S H w e n h t blank clear :=
    ⟨fun _ _ => Nat.zero_le _,by simp [Trail,top,blank],.empty D.toDAG D.depth⟩
  obtain ⟨q,c,k,y,z⟩ := x.collect D g W.order (fun i u j => W.sub (by
    rw [W.offer i u,marked] at j; split at j <;> simp_all only [lt_self_iff_false]))
  have v := z.total
  rw [show load S blank = 0 by simp [load,blank],zero_add,W.grant] at v
  have s : load S (top t q) ≤ 2*M := Nat.le_of_mul_le_mul_left
    ((cells_le (p:=q)).trans (v.trans r)) D.rate
  have a₀ := (card_le_card W.within).trans (by rw [Nat.card_Ico] : (Ico lo hi).card ≤ hi-lo)
  have a₁ : (stems H h clear).card ≤ S.card := card_le_card ((filter_subset ..).trans D.sub)
  have a₂ := reset_le D z.fit.limit
  have a₃ := z.cost
  have u : load S (top t q) ≤ n*(4*n) := by
    have v₁ : S.card ≤ n := by have := W.stop;omega
    exact le_trans (load_const (fun i m => (top_le D.rate (z.fit.limit _ m)).trans (W.cut i m)))
      (Nat.mul_le_mul_right _ v₁)
  refine ⟨q,c,k,y,?_,by omega,z.fit.trail,z.fit.limit,by have := want_le (S:=S) (w:=w) (t:=t) (p:=q);omega,?_⟩
  · unfold fuel
    have u₀ := W.stop
    rw [show n*(4*n) = 4*(n*n) by ring] at u;rw [mul_assoc]
    omega
  intro d U V f o
  have u₀ := z.use o
  rw [load_marked ((f.trans W.sub).trans W.within) (fun j a₄ => W.gives (f a₄))] at u₀
  exact le_trans (Nat.le_add_left _ _) (u₀.trans due_le)


end NR15.Sponsor
