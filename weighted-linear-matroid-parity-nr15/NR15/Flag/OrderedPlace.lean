import NR15.Flag.OrderedLedger

/-! A stored ledger is a basis for exactly the off-stem physical
coordinates. In particular its length is known from the ordinary
ownership table alone. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {u n : ℕ} {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}

namespace Ledger
variable {d : Ledger F N L} {j : Fin d.n}
    (a : Shape R p s P)
    (e : (fun k => forget (Q k)) = P)
    (b : Valid d (Q k) (R.hub k) p s)

theorem Valid.nonzero (b : Valid d (Q k) (R.hub k) p s) (j : Fin d.n) :
    d.column j ≠ 0 :=
  (b.pack.subindep (a:=some) (fun _ _ e => Option.some.inj e) (fun _ => by simp)).ne_zero j

include a e b in
theorem inside (j : Fin d.n) (i : Fin N) (u : d.column j i ≠ 0) :
    R.ofAxis i = k ∧ i ≠ R.hub k := by
  have g : i ≠ R.hub k := by
    intro v
    rw [v] at u
    exact u (b.pack.free (some j))
  refine ⟨?_,g⟩
  by_contra h
  have z : span F {y | ∃ B, B ≠ ∅ ∧ applyAt (Q k) B y} ≤
      LinearMap.ker ((coord F i).comp (response (coord F (R.hub k)))) := by
    apply span_le.mpr
    rintro _ ⟨_,_,_,_,_,t⟩
    exact Pf.Tag.Setting.outsideStar (i:=i) (realizes a k) h g (Real e t)
  have w := z (b.pack.original (i:=some j) (by simp))
  change response (coord F (R.hub k)) (spoke F (R.hub k) (d.slides (some j))) i = 0 at w
  rw [spoke_read _ _ (b.pack.free _)] at w
  exact u w

include a e b in
theorem axis_mem (x : R.ofAxis i = k) (r : i ≠ R.hub k) :
    axis F i ∈ span F (Set.range d.column) := by
  have u : span F (tightSet (P k)) ≤
      (span F (Set.range d.column)).comap (response (coord F (R.hub k))) := by
    apply span_le.mpr
    rintro _ ⟨w,t,y,l⟩
    rw [← e] at l
    obtain ⟨_,z⟩ := l
    refine span_mono ?_ (b.pack.columns ⟨w,t,y,z⟩)
    rintro _ ⟨_|j,m,rfl⟩
    · exact (m rfl).elim
    exact ⟨j,rfl⟩
  rw [(realizes a k).span] at u
  have h := u (subset_span (show basisElt F i * basisElt F (R.hub k) ∈
      Wedge.stars F (R.hub k) {i | R.ofAxis i = k} from Or.inr ⟨i,x,r,rfl⟩))
  rw [Submodule.mem_comap,basisElt,basisElt,response_pair] at h
  simpa [coord,axis,r,Ne.symm r] using h

def arms (R : Hubs D H) (k : H) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun i => R.ofAxis i = k ∧ i ≠ R.hub k)
    (fun _ => Classical.propDecidable _) univ

theorem dim (F : Type) [Field F] (G : Set (Fin N)) :
    finrank F (zone F G) = #(univ.filter fun i => i ∈ G) := by
  apply le_antisymm (zone_bound F G)
  let V := univ.filter (fun i => i ∈ G)
  let f := fun i : ↥V => axis F i.val
  have v : LinearIndependent F f := by
    have h := (Pi.basisFun F (Fin N)).linearIndependent.comp
      (Subtype.val : ↥V → Fin N) Subtype.val_injective
    simpa only [Function.comp_def,Pi.basisFun_apply,f,axis] using h
  have sub : span F (Set.range f) ≤ zone F G := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact atom (mem_filter.mp i.prop).2
  have n := linearIndependent_iff_card_eq_finrank_span.mp v
  rw [Set.finrank,Fintype.card_coe] at n
  change #V ≤ _
  rw [n]
  exact Submodule.finrank_mono sub

include a e b in
theorem length : d.n = #(arms R k) := by
  have t : LinearIndependent F d.column :=
    b.pack.subindep (a:=some) (fun _ _ e => Option.some.inj e) (fun _ => by simp)
  let G := {i | R.ofAxis i = k ∧ i ≠ R.hub k}
  have u : span F (Set.range d.column) = zone F G := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact zone_iff.mpr (inside a e b j)
    exact TF.zone_le (fun _ x => axis_mem a e b x.1 x.2)
  have t₁ : d.n = finrank F (zone F G) := by
    rw [← u]
    simpa only [Set.finrank,Fintype.card_fin] using linearIndependent_iff_card_eq_finrank_span.mp t
  exact t₁.trans (dim F G)

end Ledger
end NR15.Flag.Ordered
