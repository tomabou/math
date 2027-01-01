import FastLDMI.Armed.Vertical

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Tier.Sectional
variable {Z : V → Prop}

theorem shows_pane (v : Span Z e) (t : ∀ i ∈ J, Z i) (l : Borderless Z L)
    (u : IsUnit L.det) (a : Shows (pane L A J) D) :
    Shows (pane (L.submatrix e e) (A.submatrix e e) (pull e J)) (pull e D) := by
  classical
  rw [Shows,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_surjective_iff_isUnit] at a ⊢
  intro w
  obtain ⟨x,k⟩ := a (Function.extend e w 0)
  refine ⟨x ∘ e,?_⟩
  rw [← top_mv,← pane_top v t l u,top_mv,k]
  exact funext fun i => v.inj.extend_apply _ _ i

theorem shows_in (t : ∀ i ∈ J, Z i) (l : Borderless Z L)
    (a : Shows (pane L A J) D) (k : i ∈ D) : Z i := by
  obtain ⟨_,⟨x,rfl⟩,n⟩ := Tier.Track.shows_nonzero a k
  by_contra y
  exact n (proj t l A x y)

theorem pull_child (e : U → V) (m : V → V) (D : Finset V) (k : V) :
    pull (Subtype.val : Part (m ∘ e) k → U) (pull e D) = pull (Small.childIndex m e k) D := by
  ext i; simp [Small.childIndex]

theorem pull_pattern (e : U → V) (t : Function.Injective e) (r s : U) (n : s ≠ r) :
    pull e (pattern (e s) (e r)) = pattern s r := by
  ext i
  simp [pattern_pair n,pattern_pair (t.ne n),t.eq_iff]

def Below (C D : Finset V) (m : V → V) (k : V) := ∀ i ∈ C, i ∈ D → m i = k

theorem Eyes.piece (a : Eyes P D e b.q L r s) (z : Surface P (Isle.inside C) b L)
    (v : Span (Isle.inside C) e) (k : V) (g : Below C D b.m k) :
    ∃ x y : Part (b.m ∘ e) k, x.val = r ∧ y.val = s ∧
      Eyes P D (Small.childIndex b.m e k) b.q L x y := by
  let w := Subtype.val (p:=fun i => (b.m ∘ e) i = k)
  have i : Function.Injective w := Subtype.val_injective
  have t : ∀ i ∈ pull e D, (b.m ∘ e) i = k :=
    fun i d => g _ (v.mem _) ((mem_pull ..).mp d)
  have n := (z.localMap v).border k
  have h : Shows (pane (L.submatrix e e) (P.mat.submatrix e e) (pull e D)) (pattern s r) := a.2
  have b₀ := shows_in t n h (i:=r) (by simp [pattern_pair a.1])
  have c₀ := shows_in t n h (i:=s) (by simp [pattern_pair a.1])
  let x : Part (b.m ∘ e) k := ⟨r,b₀⟩
  let y : Part (b.m ∘ e) k := ⟨s,c₀⟩
  have j : y ≠ x := fun d => a.1 (congrArg Subtype.val d)
  refine ⟨x,y,rfl,rfl,j,?_⟩
  have p := shows_pane (Span.subtype _) t n (z.unit v) h
  have d : pattern s r = pattern (w y) (w x) := rfl
  rw [d,pull_pattern w i x y j,pull_child] at p
  exact p

theorem fee_eq (v : Span (Isle.inside C) e) :
    fee P D e = ∑ i ∈ C, if i ∈ D then P.pay i else 0 := by
  rw [← sum_filter]
  exact sum_bij (fun i _ => e i) (fun i d => mem_filter.mpr ⟨v.mem i,(mem_pull ..).mp d⟩)
    (fun i _ j _ d => v.inj d) (fun j p => by
      obtain ⟨m,n⟩ := mem_filter.mp p
      obtain ⟨i,d⟩ := v.fill j m
      exact ⟨i,(mem_pull ..).mpr (d.symm ▸ n),d⟩) (fun _ _ => rfl)


end
end FastLDMI.Armed
