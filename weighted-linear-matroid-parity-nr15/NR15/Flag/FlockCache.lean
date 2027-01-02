import NR15.Flag.Flock
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Tier.Fold (Slot Body Child)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K i j k l n o r₀ : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ r u z : Slot x}
    {a : Fin N} {c d : Bool}
namespace Flock

def footprint (p : Level.Sound N x) (q : Slot x) (k : ℕ) :=
  if k = 0 then ∅ else Body p (cell p q (k-1))
@[simp] theorem vacant (p : Level.Sound N x) (q : Slot x) : footprint p q 0 = ∅ := by
  simp [footprint]
@[simp] theorem filled (p : Level.Sound N x) (q : Slot x) :
    footprint p q (pos p q+1) = Body p q := by
  simp [footprint,cell_here (under.self p q)]
theorem foot {pick : Slot x → Fin N} (w : Linked p q pick)
    (b : k ≤ pos p q+1) (h : 0 < k) :
    footprint p q k = region p q pick (time p q k) := by
  cases k with
  | zero => omega
  | succ k =>
    have v := Nat.le_of_succ_le_succ b
    have f := (end_beat (current v).1).finalArea w
    rw [finalArea_last,Nat.sub_add_cancel (show 1 ≤ finish p (cell p q k) by
      rw [closedAt];omega),finish_at v] at f
    simpa [footprint] using f.symm

theorem foot_sub (b : k ≤ pos p q+1) : footprint p q k ⊆ Body p q := by
  cases k with
  | zero => simp
  | succ k => simpa [footprint] using (current (Nat.le_of_succ_le_succ b)).1.2.2

structure Cache (p : Level.Sound N x) (b : Slot x → ℕ) : Prop where
  bound (q : Slot x) : b q ≤ pos p q+1
  stays {q r : Slot x} {a : Fin N} : root p q → root p r → ticket p r < ticket p q →
    a ∈ footprint p q (b q) → a ∈ Body p r → b r = pos p r+1

theorem cold (p : Level.Sound N x) : Cache p (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _,fun _ _ _ h _ => by simp at h⟩

variable {P : Slot x → Prop}

theorem descendants (cs : ∀ q r, Child p q r → P q → P r)
    (d : Torch.Above p q r) (v : P q) : P r := by
  induction r using (measure (fun z : Slot x => Fold.top z)).wf.induction with
  | h r ih =>
    by_cases l : q = r
    · rwa [← l]
    obtain ⟨s,a,b⟩ := d.lift l
    exact cs _ _ b (ih s (show Fold.top s < Fold.top r by
      rw [b.1];exact Nat.lt_succ_of_le (Fold.depth p s)) a)

theorem closed (p : Level.Sound N x) (P : Slot x → Prop) [DecidablePred P]
    (cs : ∀ q r, Child p q r → P q → P r) :
    Cache p (fun q => #((cone p q).filter P)) := by
  have b (q : Slot x) : #((cone p q).filter P) ≤ pos p q+1 :=
    (card_le_card (filter_subset _ _)).trans_eq (Ridge.count _ _)
  have down {q r} (l : under p q r) : P q → P r :=
    descendants cs ⟨l.1,l.2.2⟩
  refine ⟨b,?_⟩
  intro q r a v w i h e
  change a ∈ footprint p q #((cone p q).filter P) at h
  rw [footprint] at h
  split at h
  · simp at h
  rename_i t
  let s := cell p q (#((cone p q).filter P) - 1)
  obtain ⟨u,y⟩ := current (q:=q) (p:=p) (show #((cone p q).filter P)-1 ≤ pos p q by
    have := b q;omega)
  have m : P s := by
    by_contra l
    have j : ((cone p q).filter P) ⊂ cone p s := by
      refine ⟨fun z f => ?_,fun k => l (mem_filter.mp (k (mem_cone.mpr (.self _ _)))).2⟩
      have g := mem_cone.mp (mem_filter.mp f).1
      refine mem_cone.mpr ((u.time_iff g).mp ?_)
      by_contra! k
      exact l (down ((g.time_iff u).mp k.le) (mem_filter.mp f).2)
    have := (card_lt_card j).trans_eq (Ridge.count _ _)
    unfold s at this
    omega
  have f : P r := descendants cs (earlier w v e u h i).2.1 m
  rw [show ((cone p r).filter P) = cone p r by
    exact filter_eq_self.mpr fun z t => down (mem_cone.mp t) f]
  exact Ridge.count _ _

variable {M : ℕ} {y : Cabinet F} {σ : Fin N → Fin M} {evt : Log} {Z : Set (Fin N)}
    (p₀ : Level.Sound N x) (p₁ : Level.Sound M y)
    (g₀ : Ordered.Growing N x 0) (m : Retained x y evt σ Z)
include g₀ m
theorem eraseCache : Cache p₀ (cut p₀ evt) := by
  refine closed _ _ ?_
  intro q r c u
  exact guarded p₀ g₀ m (marked_top p₀ g₀ m u) c

theorem createCache : Cache p₁ (base p₀ p₁ evt σ) := by
  refine closed _ _ ?_
  rintro z z' c ⟨q,v⟩
  obtain ⟨r,_,u⟩ := v.child_back p₀ p₁ g₀ m c
  exact ⟨r,u⟩

end Flock
end NR15.Flag.Aux.Ridge
