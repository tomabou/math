import FastLDMI.Gale.Branches

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

variable {F : I → Site V K} {U W : Finset I}
    {l j₀ k₀ : I} {p m : V}
structure View (h : V → V) (B : Matrix V V K) (s : Finset V) (f : V → K)
    (F : I → Site V K) (U : Finset I) : Prop where
  calm : Calm h B s
  sub : ∀ i ∈ U, (F i).zone ⊆ s
  active : ∀ i ∈ U, Bright h B (F i)
  disjoint : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Disjoint (F i).zone (F j).zone
  orth : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (F i).orth (F j) B
  source : ∀ i ∈ U, (F i).off f
  off : ∀ j ∈ s, dark F U j → f j = 0
  vanish : ∀ j ∈ s, dark F U j → ∀ i ∈ U, ∀ v, (F i).inside v → (B *ᵥ v) j = 0
  exact : ∀ r, sees h B s f r ↔ ∃ i ∈ U, ¬ (F i).off r

open Scan Arms.ScanView
variable {D : Data V K} {T : State V K} {M : Model D} {r v : V → K}

variable {a₀ : Proper D}

theorem survey (u : T.Closed a₀.model) (c : Calm D.hub D.B univ) (b : Fine D T) :
    View D.hub D.B univ D.c (site D T) (roots T) := by
  refine ⟨c,fun _ _ => subset_univ _,fun _ => Gale.active u c b,?_,
    fun _ m _ n => Gale.orth u b m n,
    fun _ => Gale.source u b,
    fun _ _ k => Gale.sleep u (dark_off u k),
    fun _ _ k _ m _ p => Gale.dormant u b m p (dark_off u k),?_⟩
  · intro i m j n e
    exact disjoint_left.mpr fun _ x y => e ((mem_site.mp x).symm.trans (mem_site.mp y))
  intro r
  rw [sees_iff a₀.fix,←u.detects_iff a₀, Gale.detects u b]

theorem View.unique (u : View h B s f F U) (a : j₀ ∈ U) (b : k₀ ∈ U)
    (x : i ∈ (F j₀).zone) (y : i ∈ (F k₀).zone) : j₀ = k₀ :=
  by_contra fun z => disjoint_left.mp (u.disjoint _ a _ b z) x y

theorem View.silent (u : View h B s f F U) (l : ¬sees h B s f v)
    (m : j₀ ∈ U) : (F j₀).off v :=
  not_not.mp fun e => l ((u.exact v).mpr ⟨_,m,e⟩)

theorem View.found (u : View h B s f F U) (n : i ∈ s) (z : f i ≠ 0) :
    ∃ j ∈ U, i ∈ (F j).zone := by
  by_contra! b
  exact z (u.off i n b)


end
end FastLDMI.Gale
