import NR15.WP.Wallet

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}

variable {U₀ : Caps} {r' : ℕ → ℕ} {χ' : ℕ → Bool} {Y' B' : Columns F}

theorem turnover (S₀ : S ⊆ living R V A a b P)
    (g : DP.Open R V A) (e : Bipartite R V A γ χ)
    (w : Best R (Pair V A a b) P) (v : Grouped p r) (h : Heads V s)
    (u : ∀ i ∈ V, p.key (s i) = p.key i)
    (l : Heads (V ∩ S) r') (m : Coarsens (V ∩ S) r r') (o : DP.Open S (V ∩ S) B')
    (d : ∀ i ∈ V ∩ S, i ∉ E → χ' i = χ i ∧ ∀ j ∈ S, B' i j = DP.act P j (Y' j) (A i)) :
    (wallet V (living R V A a b P) s r χ U₀ β).card +
      2*(band (leaders (V ∩ S) r') χ' β).card ≤
    2*(band (leaders V s) χ β).card + 2*((U₀ β).card + (P ∩ V).card + E.card) := by
  let W := living R V A a b P
  have sr : S ⊆ R := fun _ t => (mem_living.mp (S₀ t)).row.1
  have c := p.cuts.classes g v.2.1 v.1
  have y : (band (leaders (V ∩ S) r') χ' β).image r ⊆
      band (leaders V r) χ β ∩ W ∪ (P ∩ V ∪ E).image r := by
    apply image_subset_iff.mpr
    intro j hj
    have t := mem_inter.mp (l.leaders_iff.mp (mem_band.mp hj).1).1
    exact retain (mem_living.mp (S₀ t.2)) t.1 c g w e sr l m o d hj
  have t := (card_le_card y).trans (card_union_le ..)
  rw [card_image_of_injOn ((m.inj l).mono (show (↑(band (leaders (V ∩ S) r') χ' β) :
      Set ℕ) ⊆ ↑(leaders (V ∩ S) r') from fun _ h => (mem_band.mp h).1))] at t
  have k := wallet_fee (S:=W) (χ:=χ) (U₀:=U₀) (β:=β) (v.coarse h u) h v.1
  have j : ((P ∩ V ∪ E).image r).card ≤ (P ∩ V).card + E.card :=
    card_image_le.trans (card_union_le ..)
  unfold W at k t
  omega

theorem Lone.external (h : Lone p s χ T i) (f : Patron p s χ T)
    (g : DP.Open R V A) (e : Bipartite R V A γ χ)
    (w : p.Agrees i a) (t : Colored R γ a false) (z : j ∈ R) (l : j < i) : a j = 0 := by
  have v := (f.old.leaders_iff.mp h.old).1
  obtain ⟨k,hk,u⟩ := g.live i v
  have m := (short_old g v).index hk u
  have y := (e _ v).disjoint t (by simp [h.black]) hk u
  have n := (p.agrees v).determinant w hk (h.out f m) z (h.out f l)
  rw [y,zero_mul] at n
  exact (mul_eq_zero.mp n).resolve_left u

theorem White.opened (h : White p s χ T i) (f : Patron p s χ T)
    (g : DP.Open R V A) (e : Bipartite R V A γ χ)
    (v : i ∈ leaders V s) (k : χ i = true)
    (w : p.Agrees i a) (t : Colored R γ a false) (z : Present R a) (l : Short R a i) :
    Full p s χ T i := by
  rcases h.split with u|⟨j,m,r⟩
  · exact u
  have n := f.unique j m.old m.black m.fresh _ v k r.symm
  subst j
  obtain ⟨b,hb,sb⟩ := z
  exact False.elim (sb (m.external f g e w t hb (l.index hb sb)))

end NR15.WP
