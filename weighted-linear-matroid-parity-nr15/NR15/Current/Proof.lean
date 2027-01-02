import NR15.Current.Card
import NR15.Current.Relay
import NR15.Cone.Maps
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Current

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false

open NR15.Cone NR15.Root.High.Logbook NR15.Mouth
variable {P P' : Scale} {k₀ : ℕ} {C : Matrix (Fin n) (Fin n) F}


variable [NeZero n]
def hue (a : Layout p S n) (J : Selection p) (T : Selection r) (x : Tableau F) :=
  switched (leafBits n x) (a.used J T).reverse

theorem shade (d₀ : Next P P' n m)
    (v₀ : Dark P (leafBits n x)) (v₁ : Dark P' (hue (layout τ) J T x ∘ e))
    (c : Restart.Colors τ x) :
    ∀ i, e i ∉ ((layout τ).order J).toFinset → Balance.val P' i ≤ Balance.val P (e i) := by
  intro i z
  have t : i.val < P'.2.1 → (e i).val < P.2.1 := by
    intro k
    apply (v₀ _).mp
    by_cases a₀ : e i ∈ (layout τ).cuts T
    · obtain ⟨j,_,r⟩ := (layout τ).single.mp a₀
      rw [← r]
      exact c.1 j
    have s := (v₁ i).mpr k
    rw [List.mem_toFinset] at z
    simpa only [Function.comp_apply,hue,switched,Layout.used,List.mem_reverse,
      List.mem_append,z,a₀,or_self,ite_false] using s
  unfold Balance.val Mouth.value
  rw [d₀.bases]
  split_ifs <;> omega

theorem slide (z : Next P P' n m) (b : Archived a α q x θ f)
    (h : Holds A w L J S a d v l x) (c : Masks u K T) (t₀ : Tight A w L J S K T)
    (v₀ : Dark P (leafBits n x)) (v₁ : Dark P' (hue a (J ∆ K) T x ∘ e))
    (i₁ : Outline n f t) (i₂ : Cone.Maps e t g) :
    Slide P P' e f g := by
  have a₀ (k) (r : k < f.1) : Old.area n f k = e '' Old.area m g k :=
    (i₁.area _ r).symm.trans (i₂.zone (r.trans_eq i₁.len))
  refine ⟨i₂.size.trans i₁.len.symm,a₀,fun k r =>
    (i₂.slots.time k (r.trans_eq i₁.len)).trans (i₁.time _ r),?_⟩
  intro k r
  obtain ⟨Z,y,s,e₀,m⟩ := turns b h c t₀ k r
  have o : Set.BijOn e (Old.area _ g k) (Old.area _ f k) := by
    rw [a₀ _ r]
    exact ⟨Set.mapsTo_image _ _,e.injective.injOn,fun _ h => h⟩
  exact bound z v₀ v₁ o Z y s e₀ (fun j h => m _ (o.1 h))


end NR15.Current
