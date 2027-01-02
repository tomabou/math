import NR15.Tier.ZaEcho

/-! Contact redistribution preserves the pin, the column and the postorder number at each positive node. -/
set_option autoImplicit false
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

open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

open NR15.Tier.Track
variable {avoid : Set I}

variable {gate : Set I → Prop}

def RecordedEcho (gate : Set I → Prop) (Δ avoid : Set I) (σ : Session F I) (o : ℕ) (r : Bool) (α : Structure I) (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q B, Kept (Resonant (fun L => gate L ∧ Disjoint L avoid) Δ (WrittenAt σ)) r o α π p s Q B ∧ ∀ z, B z = (innerBlock α K).C (A₀ z)

theorem RecordedEcho.merge (a : RecordedEcho gate Δ avoid σ o r α π p s A₀ K) (b : RecordedEcho gate Δ avoid σ (o+α.nodes) r β π p s C₀ K)
    (d : Disjoint α.zone β.zone) : RecordedEcho gate Δ avoid σ o r (.merge α β) π p s (A₀.trans C₀) K := by
  obtain ⟨_,A₁,g,h⟩ := a
  obtain ⟨_,C₁,u,v⟩ := b
  refine ⟨_,_,.merge g u d,?_⟩
  intro z
  rw [inner_join d,Form.combine,LinearEquiv.trans_apply,LinearEquiv.trans_apply,h]
  have y : WithinAxes (pairing (innerBlock α K)) α.zone := by
    intro S e x m
    exact m.contract _
  have c := u.clean.built.confined.commute d.symm y (inner_remote _ _) (A₀ z)
  rw [pairing_apply,pairing_apply,v] at c
  rw [← c,← Form.combine,← Form.combine]
  congr 2
  apply form_ext
  intro i j
  exact add_comm _ _

theorem sound_empty (K : Form F V) (r : Bool) (π p s : I → ℤ) :
    RecordedEcho gate Δ avoid σ o r .void π p s (LinearEquiv.refl F D) K := by
  have a : innerBlock .void K = Contacts.emptyForm := by
    apply form_ext
    intro i j
    rw [inner_at,ite_eq_right (by simp [Structure.together])]
    rfl
  refine ⟨_,_,.void,?_⟩
  intro x
  rw [a,Contacts.empty]

theorem sound_pair (m : Legal p s (innerBlock (.pair j i) K)) (odd : ∀ i, s i % 2 = 1)
    (n : i ≠ j) (y : ∀ k ∈ ({j,i} : Set I), π k = p k) (a : s j = s i) :
    RecordedEcho gate Δ avoid σ o r (.pair j i) π p s (LinearEquiv.refl F D) K := by
  have t (k) (u : k ∈ ({j,i} : Set I)) : s k = s i := by
    simp at u
    rcases u with rfl | rfl
    · exact a
    · rfl
  have h : innerBlock (.pair j i) K = Contacts.emptyForm := by
    apply form_ext
    intro k l
    change _ = 0
    by_contra d
    have e := (m _ _ d).2
    rw [inner_at] at d
    split at d
    next v =>
      obtain ⟨c,b⟩ := Structure.member v
      have := odd i
      rw [t _ c,t _ b] at e
      omega
    · contradiction
  refine ⟨_,_,.pair n y odd,?_⟩
  intro x
  rw [h,Contacts.empty]

set_option maxHeartbeats 1400000 in
theorem Taped.recorded (c : Taped (Resonant gate Δ (WrittenAt σ)) r o α π p s P₀ A₀) (odd : ∀ i, s i % 2 = 1)
    (a : α.uniform s) (g : Legal p s (innerBlock α K)) : RecordedEcho gate Δ avoid σ o r α π p s A₀ K := by
  induction c generalizing K with
  | void => exact sound_empty _ _ _ _ _
  | pair n v _ => exact sound_pair g odd n v a
  | @merge idx α β _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [Structure.uniform] at a
    exact (ih odd a.1 (inner_sub (α:=.merge α β) (fun _ _ h => Or.inl h) g)).merge
      (ik odd a.2 (inner_sub (α:=.merge α β) (fun _ _ h => Or.inr h) g)) d
  | @raise idx α π p s P₀ A₀ l j v h A d pos u y leg off small range valid entry ih =>
    let B := innerBlock (.stretchBy l α) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((g.back pos.le).undo y)
    obtain ⟨Q,C₀,f,z⟩ := ih odd a (inner_legal _ m)
    have w : ∀ i ∉ α.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ α.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have r₀ := same_valid d.built f.clean.built odd pos y (outer_legal _ m) g (valid _ pos) e
    refine ⟨_,_,.raise (h:=h) f pos u y (outer_legal _ m)
      (fun i v => outer_out (v₀ i v)) (out_zero _ _) small range r₀ ⟨entry.1.other,?_⟩,e⟩
    exact fun h => (entry.2 h.1).contact g (fun X _ => e _)
  | adjust _ z e ih =>
    obtain ⟨_,_,h,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.symm))
      (inner_fine g (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.symm⟩))
    exact ⟨_,_,.adjust h z e,f⟩

end Spin

end NR53.Wedge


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

open NR15.Tier.Track
variable {avoid : Set I}

variable {gate : Set I → Prop}

def RecordedEcho (gate : Set I → Prop) (Δ avoid : Set I) (σ : Session F I) (o : ℕ) (r : Bool) (c : Upper I) (ρ : I → I)
    (π p s : I → ℤ) (A₀ : Op) (K : Form F V) :=
  ∃ Q R B H, Refined r c ρ π p s Q R B H ∧
    Kept (Resonant (fun L => gate L ∧ Disjoint L avoid) Δ (WrittenAt σ)) r o c ρ π p s R B ∧
    ∀ z, baked H B z = (innerBlock c.full K).C (A₀ z)

theorem RecordedEcho.real {idx : ℕ} (a : Spin.Taped (Resonant gate Δ (WrittenAt σ)) r idx α π p s P₀ A₀)
    (o : ∀ i, s i % 2 = 1) (v : α.uniform s) (m : Legal p s (innerBlock α K)) :
    RecordedEcho gate Δ avoid σ idx r (.real α) ρ π p s A₀ K := by
  obtain ⟨Q,C₀,t,e⟩ := a.recorded (avoid:=avoid) o v m
  have d : baked (Contacts.emptyForm (F:=F) (I:=I)) C₀ = C₀ := by
    ext z
    rw [baked_apply,Contacts.empty]
  refine ⟨Q,Q,C₀,Contacts.emptyForm (F:=F) (I:=I),⟨.real t.clean,.zero _ _ _,t.clean.built.good,?_,rfl⟩,.real t,?_⟩
  · rw [d];exact .real t.clean.built
  rw [d];exact e

theorem RecordedEcho.cut {idx : ℕ} (pos : 0 < l) (pin : j ∈ α.zone) (names : ∀ i ∈ α.zone, ρ i = j)
    (v : ∀ i ∈ α.zone, π i = p i) (o : ∀ i, s i % 2 = 1)
    (m : Legal p s (innerBlock (.stretchBy l α) K)) :
    RecordedEcho gate Δ avoid σ idx r (.cut l α) ρ π p s (LinearEquiv.refl F D) K := by
  let U := innerBlock (.stretchBy l α) K
  have e : Residue (.cut l α) π s U := by
    refine ⟨inner_fine m (fun i h => ⟨(v i h).symm,rfl⟩),?_⟩
    intro i k a
    by_contra h
    exact a ((inner_at _ _).trans (ite_eq_right h))
  have f := leaf_exposed (F:=F) (p:=p) (j:=j) (L:=α.zone) o
  have b := f.corrected m.zero_slack
  refine ⟨_,_,.refl _ _,U,
    ⟨.cut pos pin names v o,e,⟨⟨b.empty,b.bound,rfl⟩,?_⟩,?_,?_⟩,.cut pos pin names v o,fun _ => rfl⟩
  · rintro _ _ _ _ ⟨_,_,g,rfl,_⟩
    exact (leaf_place pin g).contract U
  · exact (Reads.cut (F:=F) (l:=l) pin names v).trans (pairing U) _
  exact b.span.trans f.span.symm

/-! Normalizing a physical reversal preserves the actual postorder fields. -/
theorem RecordedEcho.merge (a : RecordedEcho gate Δ avoid σ o r c ρ π p s A₀ K)
    (b : RecordedEcho gate Δ avoid σ (o+c.nodes) r d₀ ρ π p s C₀ K) (d : Disjoint c.zone d₀.zone) :
    RecordedEcho gate Δ avoid σ o r (.merge c d₀) ρ π p s (A₀.trans C₀) K := by
  obtain ⟨_,_,_,_,g,t,h⟩ := a
  obtain ⟨_,_,_,_,u,t',v⟩ := b
  refine ⟨_,_,_,_,g.join u d,.merge t t' d,?_⟩
  intro z
  rw [meet g.tree.build.confined u.residue.confined d,full,inner_join d,Form.combine,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply,h]
  have y : WithinAxes (pairing (innerBlock c.full K)) c.zone := by
    intro S e x m
    exact m.contract _
  have w := u.confined.commute d.symm y (inner_remote _ _) (A₀ z)
  rw [pairing_apply,pairing_apply,v] at w
  rw [← w,← Form.combine,← Form.combine]
  congr 2
  apply form_ext
  intro i j
  exact add_comm _ _

theorem Taped.recorded {start : ℕ} (g : Taped (Resonant gate Δ (WrittenAt σ)) r start c ρ π p s P₀ A₀) (o : ∀ i, s i % 2 = 1)
    (a : c.uniform s) (legal : Legal p s (innerBlock c.full K)) :
    c.hidden ⊆ avoid → RecordedEcho gate Δ avoid σ start r c ρ π p s A₀ K := by
  intro cover
  induction g generalizing K with
  | real h => exact RecordedEcho.real h o a legal
  | cut d e f u _ => exact RecordedEcho.cut d e f u o legal
  | @merge idx c d₀ _ _ _ _ _ _ _ _ _ _ d ih ik =>
    rw [uniform] at a
    exact (ih o a.1 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inl h) legal) (Set.Subset.trans Set.subset_union_left cover)).merge
      (ik o a.2 (inner_sub (α:=c.full.merge d₀.full) (fun _ _ h => Or.inr h) legal) (Set.Subset.trans Set.subset_union_right cover)) d
  | @raise idx c ρ π p s P₀ A₀ l j v h A g pos u y leg off small range valid entry ih =>
    let B := innerBlock (.stretchBy l c.full) K
    let U := A.plus (B.pull (rebase j v))
    have m : Legal p s U := leg.plus ((legal.back pos.le).undo y)
    obtain ⟨Q,Q',C₀,H,f,tape,z⟩ := ih o a (inner_legal _ m) cover
    have w : ∀ i ∉ c.zone, B.val (axis F i) = 0 := fun _ e => inner_out e
    have v₀ : ∀ i ∉ c.zone, U.val (axis F i) = 0 := give_back off w u small
    have e := cascade z
    have t := f.together g.built.reads o pos y (outer_legal _ m) legal (valid _ pos) e
    have u₀ (m' : ℤ) (d : 0 < m') :=
      installed_valid o (outer_legal _ m) y f.tree.build.good.sound
        (show (generatedBy Q').map (peak p (outerBlock c.full U) j v) = _ by rw [← f.span];exact t) d
    refine ⟨_,_,_,_,f.raise (h:=h) o pos u y (outer_legal _ m)
      (fun _ v => outer_out (v₀ _ v)) (out_zero _ _) small range t,
        .raise tape pos u y (outer_legal _ m) (fun _ v => outer_out (v₀ _ v))
          (out_zero _ _) small range u₀ ⟨entry.1.other,?_⟩,e⟩
    exact fun h => (entry.2 h.1).visible legal cover f.residue e h.2
  | adjust _ z e ih =>
    obtain ⟨_,_,_,_,h,tape,f⟩ := ih z (a.congr (fun i h => (e i h).2.2.1.symm))
      (inner_fine legal (fun i h => ⟨(e i h).2.1.symm,(e i h).2.2.1.symm⟩)) cover
    exact ⟨_,_,_,_,h.adjust z e,.adjust tape z e,f⟩


end Upper
end NR53.Wedge.Spin.Deferred

