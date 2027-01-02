import NR15.Flag.AuxComplete
import NR15.Flag.FloodHeavy
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)



open Bundle
variable {l : ChildrenAt z k}
    {W : Fin (d l).n → Fin N → F}
    {W' : Fin (d' (I l)).n → Fin M → F}
    (o : Under x (g+1) (childAt z k l) s (d l) W)
    (o' : Under y (g'+1) (childAt z' k' (I l)) s' (d' (I l)) W')
    {m₀ m₁ : Packet}
    (u₀ : Stores (d l) m₀) (u₁ : Stores (d' (I l)) m₁)
    (length : Bundle.count m₀ = Bundle.count m₁)
    (prices : ∀ i < Bundle.count m₀, Bundle.price m₀ i = Bundle.price m₁ i)
    (values : ∀ (i : Fin (d l).n) (j : Fin (d' (I l)).n), i.val = j.val →
      W' j = send F σ (W i))

include r r' a₀ o o' u₀ u₁ length prices values
theorem aligned_rows : Cloned σ (d l) (d' (I l)) := by
  refine ⟨u₀.len.symm.trans (length.trans u₁.len),?_⟩
  intro i j e
  have eq : (d l).price i = (d' (I l)).price j := by
    rw [u₀.price,u₁.price,← e]
    exact prices _ (i.isLt.trans_eq u₀.len.symm)
  have v := Under.in_hub r.own r.sums r.calendar.outer (r.calendar.enters r.positive l).1 o
  have v' := Under.in_hub r'.own r'.sums r'.calendar.outer (r'.calendar.enters r'.positive (I l)).1 o'
  have sub : W i ∈ zone F (grove R k) := Shadow.upstairs l.prop (v.here i)
  have base : (d l).column i ∈ zone F (grove R k) := by
    apply zone_iff.mpr
    intro t h
    rw [(v.aligned i).exact] at h
    split at h
    · exact zone_iff.mp sub _ h
    exact (h rfl).elim
  funext t
  by_cases b : t ∈ σ '' grove R k
  · obtain ⟨t,p,rfl⟩ := b
    rw [send_at a₀.inj base p,(v.aligned i).exact,(v'.aligned j).exact,
      a₀.rate _ p,eq,values i j e,send_at a₀.inj sub p]
  have a : send F σ (W i) t = 0 := by_contradiction fun h => b (zone_iff.mp (send_zone σ sub) _ h)
  have m : send F σ ((d l).column i) t = 0 :=
    by_contradiction fun h => b (zone_iff.mp (send_zone σ base) _ h)
  rw [m,(v'.aligned j).exact,values i j e,a]
  simp

end NR15.Flag.Aux
