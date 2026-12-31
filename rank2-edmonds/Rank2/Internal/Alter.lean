import Rank2.Internal.Radar

/-! The certificates maintained by the growth algorithm. There is
no need to inspect all pairs after one move; only the pivot and
the edge used to create a new color are checked. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star
open Transfer Pencil
open Bridge (spike)

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K] {W : Cells m K}
    {A C S : Mid m K} {u t c : K}
    {i j p q k l r : Fin m} {T : Ticket m} {f : Parents m} {n : Count} {v : Bool}

def AllLive (A : Mid m K) (k : Fin m) := ∀ i ∈ leaves k, Live A k i

def scope (T : Ticket m) (v : Bool) (l : Fin m) :=
  terrain (T.root v) (T.other v) (T.path v) l.val

omit [DecidableEq K] in
theorem Pace.scope (h : Pace W (face A k) (leaves k) T f n)
    (v : Bool) (l : Fin m) : Star.scope T v l ⊆ leaves k :=
  (h.valid.tour v).terrain (h.draft.sub _) l.isLt.le

namespace Radar.Passed

variable (h : Passed A C k r u c T f t) (hr : Aligned A k r)
    (hs : Resolves A (scales (spike r (c*(t-u)))) S) (hl : AllLive A k)
include h hr hs hl

theorem live : AllLive (advance A S) k := by
  intro i hi
  let d : Query m := (true,.inr (.inr (.inr i)))
  have hg : Saved A k (places r i i i i) u c t := by
    simpa only [Plan.five,query,d,ite_true,slot,boundary,ite_eq_right hi] using h.saved d
  exact hg.first hr hs (hl i hi)

theorem retained (hg : Pace W (face A k) (leaves k) T f n) :
    Retained k T f (face A k) (face (advance A S) k) := by
  intro d
  have he (l : Fin 4) := hl _ (hg.query_mem d l)
  exact (h.saved d).transfer hr hs (he 0) (he 1) (he 2) (he 3)

theorem creation (hg : Pace W (face A k) (leaves k) T f n) (hn : n v = l.val)
    (ha : Proposal (face A k) v (scope T v l) (T.path v l) false i r)
    (hp : Proper (face A k i r) (face A k r i)) (hc : c ≠ 0) :
    Pace W (face (advance A S) k) (leaves k) T (extend f v l i)
      (Function.update n v (l.val+1)) := by
  apply (hg.move (h.retained hr hs hl hg)).extend hn ha.1
  have hi := hg.scope _ _ ha.1
  have hj := hg.valid.child (index v,true) l
  have hl' := h.live hr hs hl
  have ha' := ha.2.2
  simp only [Bool.false_eq_true,ite_false] at ha'
  exact ha'.1.create hp ha'.2.1 ha'.2.2.1 ha'.2.2.2
    (hr.pos hs.regular (mul_ne_zero hc h.change))
    (hr.step (hl _ hi) (hl _ hj) hs (hl' _ hi) (hl' _ hj))
    (hr.step (hl _ hj) (hl _ hi) hs (hl' _ hj) (hl' _ hi))

end Radar.Passed

def Broken (A C : Mid m K) (ρ : Fin m → K) (k : Fin m) (d : Slots m) :=
  (∀ i, d i ∈ leaves k) ∧ ¬Solid A C ρ k (Set.range d)

omit [DecidableEq K] in
theorem broken {ρ : Fin m → K}
    (hi : i ∈ leaves k) (hj : j ∈ leaves k) (hp : p ∈ leaves k) (hq : q ∈ leaves k)
    (he : ∀ V, i ∈ V → j ∈ V → p ∈ V → q ∈ V → ¬Solid A C ρ k V) :
    Broken A C ρ k ![i,j,p,q] :=
  ⟨fun a => quad (P := (· ∈ leaves k)) hi hj hp hq _ ⟨a,rfl⟩,
    he _ ⟨0,rfl⟩ ⟨1,rfl⟩ ⟨2,rfl⟩ ⟨3,rfl⟩⟩

omit [DecidableEq K] in
theorem broken_pair {ρ : Fin m → K} (hm : Many K) (hl : AllLive A k)
    (hi : i ∈ leaves k) (hj : j ∈ leaves k) (hn : ¬Proper (face A k i j) (face A k j i)) :
    Broken A C ρ k ![i,j,i,j] :=
  broken hi hj hi hj (fun _ h₁ h₂ _ _ hs => hn (hs.pair hm h₁ h₂ (hl _ hi) (hl _ hj)))

omit [DecidableEq K] in
theorem broken_site {ρ : Fin m → K} (hm : Many K) (hl : AllLive A k)
    (hi : i ∈ leaves k) (hn : ¬Aligned A k i) :
    Broken A C ρ k ![i,i,i,i] :=
  broken hi hi hi hi (fun _ h₁ _ _ _ hs => hn (hs.align hm h₁ (hl _ hi)))

omit [DecidableEq K] in
theorem broken_wedge {ρ : Fin m → K} (hm : Rich K) (hl : AllLive A k)
    (hi : i ∈ leaves k) (hj : j ∈ leaves k) (hp : p ∈ leaves k)
    (he : Wedge (face A k) v i j p) :
    Broken A C ρ k ![i,j,p,i] :=
  broken hi hj hp hi (fun _ h₁ h₂ h₃ _ hs =>
    hs.noWedge hm h₁ h₂ h₃ (hl _ hi) (hl _ hj) (hl _ hp) v he)

omit [DecidableEq K] in
theorem Pace.broken_four {ρ : Fin m → K} (hm : Rich K) (hl : AllLive A k)
    (hg : Pace W (face A k) (leaves k) T f (fun _ => m))
    (hb : BothColors (face A k) (leaves k)) (hf : Four (face A k) (leaves k) i j p q) :
    Broken A C ρ k ![i,j,p,q] :=
  broken hf.one hf.two hf.three hf.four (fun _ h₁ h₂ h₃ h₄ hs =>
    hg.valid.reject hg.draft hb hg.kept hf (hs.path hm h₁ h₂ h₃ h₄
      (hl _ hf.one) (hl _ hf.two) (hl _ hf.three) (hl _ hf.four) hf.path))

end Rank2.Internal.Star
