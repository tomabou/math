import NR15.Tier.VyMount

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
namespace Release

variable {F : Type} [Field F] [DecidableEq F] {n : ℕ}
  {p s π : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F}
  {u v : Fin n → Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)} {z : Roll.Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
  {X : Set (Fin n)} {γ : Upper (Fin n)}

variable {m : Menu n}

open Branched.Rescan.Period

variable [NeZero n] {x : Cabinet F} {V : Grid F} {τ : Account n}
  {J : Matrix (Fin n) (Fin n) F}
  {H U : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {Y : H → FamilyOut F (Fin n)} {W : Set H}

open NR15 NR15.Root Branched
variable {q : Fin n → Fin n} {a₀ : ℕ}

theorem roots_for (w : StageAt τ q x V J M) :
    Roots τ.root (currentPin n x) (shade n x) (evalAt n x.1.1.1.2) (piles n x) J M := by
  obtain ⟨_,_,_,_,_,a,t,v,_⟩ := w.listed
  rw [v]
  refine ⟨fun i => by simp [Wedge.home,a.own],t.alt,w.matrix.2.1,t.inject,
    t.trees,?_,t.valid,t.parity⟩
  obtain ⟨P,q⟩ := t.shelves
  intro i r
  have f : {j | Wedge.home a j = i} = {j | a.ofAxis j = a.ofAxis i} := by
    ext j
    exact (show Wedge.home a j = i ↔ a.ofAxis j = a.ofAxis i from by rw [← home_iff,r])
  rw [f]
  have w := q (a.ofAxis i)
  rw [show a.hub (a.ofAxis i) = i from r] at w
  exact ⟨_,w⟩

set_option maxHeartbeats 1000000 in
theorem Permit.view (r : Permit m τ.root X x)
    (w : StageAt τ q x V J M)
    (v : ∀ k, currentPin n x k = k →
      Shelf (Front.paint n x.1.1) (evalAt n x.1.1.1.2) (piles n x) k (part (currentPin n x) k) (T k)) :
    ∃ γ P A₀, Printed m τ.root X x (Uncut.change J M) M γ P A₀ ∧
      Parallel P (Join T (centers (currentPin n x) X)) := by
  have t := roots_for w
  let g := currentPin n x
  have y : g ⁻¹' centers g X = X :=
    Set.ext (fun i => (and_iff_left (t.fixed i)).trans (r.closed i))
  have u := shown r.width w.typed
  have f : Covers (Roll.layer x) g (evalAt n x.1.1.1.2) (piles n x) (centers g X) := by
    refine ⟨u.size,fun i _ => u.head i,fun i _ => u.price i,fun i _ => u.saved i,?_⟩
    intro i l
    exact r.flat _ (fun z => l ⟨(r.closed _).mpr z,t.fixed _⟩)
  have past (j) (_ : j ∈ centers g X) : Past (piles n x) (leafPrice n x)
      (evalAt n x.1.1.1.2) j (part g j) := by
    intro i h
    rw [leafPrice,startPrices,show currentPin n x i = j from h]
    exact ⟨t.valid _,rfl⟩
  have base (j) (_ : j ∈ centers g X) (i) (h : i ∈ part g j) :
      savedName (piles n x i) j.val 0 = (τ.root i).val := by
    have a := w.tolls.1 i
    change savedName (piles n x i) ((Repair.printed x).2.1 i.val) 0 = _ at a
    rwa [w.typed i,show currentPin n x i = j from h] at a
  obtain ⟨l,_⟩ := Release.records (T:=T) (b₀:=Collect.start (Roll.layer x))
    r.serves (Retie.sign_odd (shade n x)) f (fun k h => v _ h.2)
    (fun k h => t.trees _ h.2) past (Nat.lt_succ_self _) y.subset base
  rw [y] at l
  obtain ⟨_,γ,P,A₀,d,h,b,p,q,c,a,s⟩ := l
  change 0+γ.nodes = (logbook x).1 at d
  exact ⟨γ,P,A₀,⟨by rwa [zero_add,eq_comm] at d,h,b,p,q,c _ (.refl _),s⟩,a⟩

theorem gate (w : StageAt τ q x V J M)
    (a : (Repair.printed x).1.1 = n) (g : Release.Serves m τ.root X)
    (cl : ∀ i, τ.root i ∈ X ↔ i ∈ X)
    (flat : ∀ i ∉ X, (piles n x i).2.1 = 0) : Release.Permit m τ.root X x := by
  have u := roots_for w
  refine ⟨g,a,?_,flat⟩
  intro i
  by_cases h : (piles n x i).2.1 = 0
  · rw [Roots.flat_root u i w.typed w.tolls.1 h]
    exact cl i
  have m : i ∈ X := Classical.byContradiction fun b => h (flat i b)
  refine iff_of_true ?_ m
  by_contra b
  exact h ((u.valid _).head.mp ((u.top_size i).trans ((u.valid _).head.mpr (flat _ b))))


theorem plate (r : Permit m τ.root X x)
    (w : StageAt τ q x V J M)
    (l : (Repair.printed x).1 = (n,a₀))
    (sum : ∀ i : Fin n, Pile.Sums i.val (piles n x i)) :
    ∃ γ P A₀, Printed m τ.root X x (Uncut.change J M) M γ P A₀ ∧
      Charted n (logbook x) (rowBits n a₀) x ∧
      Canopy.Sorted n (logbook x) ∧ mat A₀ = M := by
  have a := roots_for w
  obtain ⟨T,p⟩ := a.shelfFamily
  obtain ⟨γ,P,A₀,b,_⟩ := r.view w p
  have u := b.kept
  rw [color_of l] at u
  have z₀ := Middle.shown (congrArg Prod.fst l) w.typed
  have g := live_shelves (L:=Set.univ) (T:=T) a.view a.valid
    (fun _ => Iff.rfl) (fun _ c => (c trivial).elim) z₀ (fun _ y => p _ y.2) sum
  have c := b.kept.taped.built.confined
  rw [b.zone] at c
  have j := whole a.view (fun i => (r.closed i).symm) r.flat c b.samples
  exact ⟨γ,P,A₀,b,⟨(Needles.straight u (Prefixes.ripened b.leaves) b.count).1,
    fun i => Balance.Detail.rolled g i (a.valid i)⟩,
    Canopy.collected (z:=Roll.layer x) r.width,ByOwner.sampled_map j c.one⟩

end Release
end NR53.Repair.Actual.Middle.Veil
