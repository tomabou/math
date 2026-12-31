import Rank2.Internal.Criteria

/-! A certificate on a protected set of sites survives all certified
jumps. Triple comparisons are needed in both orientations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W Z T : Cells m K}
    {V F : Set (Fin m)} {i j p q x y z : Fin m}

theorem Keeps.trans (h : Keeps W Z F) (g : Keeps Z T F) : Keeps W T F :=
  fun _ hi _ hj _ hp _ hq => (h _ hi _ hj _ hp _ hq).trans (g _ hi _ hj _ hp _ hq)

theorem Keeps.orbit (h : Keeps W Z F) (hi : i ∈ F) (hj : j ∈ F)
    (hx : x ∈ F) (hy : y ∈ F) : Orbit Z i j x y → Orbit W i j x y :=
  Or.imp (And.imp (h _ hx _ hy _ hi _ hj).same (h _ hy _ hx _ hj _ hi).same)
    (And.imp (h _ hx _ hy _ hj _ hi).same (h _ hy _ hx _ hi _ hj).same)

theorem Keeps.match_of (h : Keeps W Z F) (hi : i ∈ F) (hj : j ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (hx : x ∈ F) (hy : y ∈ F) :
    Match Z i j p q x y → Match W i j p q x y :=
  Or.imp (h.orbit hi hj hx hy) (h.orbit hp hq hx hy)

theorem Keeps.direction (h : Keeps W Z F) (hi : i ∈ F) (hj : j ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (hx : x ∈ F) (hy : y ∈ F)
    (hw : Seeds W i j p q) (hz : Seeds Z i j p q)
    (hs : Spec Z i j p q) (he : Match Z i j p q x y) :
    arrow W i j p q x y → arrow Z i j p q x y := by
  have ht := (h _ hi _ hj _ hp _ hq).spectrum hs
  intro hh
  apply (hz.total hs he).mpr
  apply mt _ ((hw.total ht (h.match_of hi hj hp hq hx hy he)).mp hh)
  exact Or.imp (h _ hy _ hx _ hi _ hj).same (h _ hy _ hx _ hp _ hq).same

theorem Keeps.acyclic (h : Keeps W Z F) (hi : i ∈ F) (hj : j ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (hw : Seeds W i j p q) (hz : Seeds Z i j p q)
    (hs : Spec Z i j p q)
    (he : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Match Z i j p q x y)
    (hn : Acyclic F (arrow Z i j p q)) : Acyclic F (arrow W i j p q) := by
  rintro x hx y hy z hz' ⟨h₁,h₂,h₃,a,b,c⟩
  exact hn _ hx _ hy _ hz' ⟨h₁,h₂,h₃,
    h.direction hi hj hp hq hx hy hw hz hs (he x hx y hy h₁) a,
    h.direction hi hj hp hq hy hz' hw hz hs (he y hy z hz' h₂) b,
    h.direction hi hj hp hq hz' hx hw hz hs (he z hz' x hx h₃) c⟩

theorem Keeps.criteria (h : Keeps W Z F) (hi : i ∈ F) (hj : j ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (hw : Seeds W i j p q) (hz : Seeds Z i j p q)
    (ha : Criteria Z F i j p q) : Criteria W F i j p q :=
  ⟨(h _ hi _ hj _ hp _ hq).spectrum ha.spec,
    fun _ hx _ hy e => h.match_of hi hj hp hq hx hy (ha.pairs _ hx _ hy e),
    h.acyclic hi hj hp hq hw hz ha.spec ha.pairs ha.first,
    h.acyclic hj hi hp hq hw.flip hz.flip (hz.reverse ha.spec)
      (fun _ hx _ hy e => (ha.pairs _ hx _ hy e).flip) ha.second⟩

theorem Keeps.seeds (h : Keeps W Z F) (hi : i ∈ F) (hj : j ∈ F)
    (hp : p ∈ F) (hq : q ∈ F) (hw : Seeds W i j p q)
    (hg : Proper (Z i j) (Z j i)) (hn : Proper (Z p q) (Z q p)) : Seeds Z i j p q :=
  ⟨(h _ hi _ hj _ hp _ hq).color hw.good hw.red,
   (h _ hp _ hq _ hi _ hj).color hw.nice hw.blue,hg,hn⟩

end Rank2.Internal.Star
