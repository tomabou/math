import NR53.GroveRegion
import NR53.PageChildLinks
import NR53.PackChildren

/-! Assign addresses to completed children and to the lower record of an ongoing class. Verify strict descent and disjointness in the accounting tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Finset Contacts Recovery
open scoped Classical

section
variable {n : ℕ} {K : Type} [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset (Fin n)} {A B : K → Finset (Fin n)} {b : K → Bool} {x y z : K} {i : Fin n} 
  {u v w : K × Bool} (h : Grove M A B b)
variable {t : K → Option K} (p : ∀ x, Picks M B b x (t x))
open Skew Skew.Hubs
variable {F : Type} [Field F] {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin n → Bool} {σ : H → Option K} {mode : K → Bool} {k : H} {key : ℕ}

include h p

def classLink (σ : H → Option K) (mode : K → Bool) (j : H) : Option (Vertex K) :=
  (σ j).map (fun y => some (y,mode y))

def returnLink (k : H) (x : K) (j : H) : Option (Vertex K) :=
  if j = k then some (some (x,false)) else none

def Complete (R : Hubs D H) (S : Set H) (σ : H → Option K) (B : K → Finset (Fin n)) :=
  ∀ j ∈ S, ∀ y, σ j = some y → ∀ i, i ∈ B y ↔ R.ofAxis i = j

theorem family (q : Complete R S σ B) {e : Vertex K}
    (ord : ∀ j ∈ S, ∀ y, σ j = some y →
      (e = none ∨ ∃ x, e = some (x,false) ∧ prior M B b y x)) :
    FamilyLinks S (h.region p e) (classLink σ mode) := by
  refine ⟨live,?_,?_⟩
  · intro j l y a
    obtain ⟨v,u,rfl⟩ := Option.map_eq_some_iff.mp a
    change zoneSet M A B b (some (v,mode v)) ⊂ zoneSet M A B b e
    rcases ord _ l _ u with rfl|⟨x,rfl,t₀⟩
    · exact proper _
    exact h.proper_of t₀
  intro j l k m d y z a r
  obtain ⟨v,u,rfl⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨w,o,rfl⟩ := Option.map_eq_some_iff.mp r
  apply h.separated (u:=(v,mode v)) (v:=(w,mode w))
  exact disjoint_left.mpr (fun i y z => d (((q _ l _ u i).mp y).symm.trans ((q _ m _ o i).mp z)))

theorem across (S : Set H) (k : H) (x : K) :
    FamilyLinks S (h.region p (some (x,true))) (returnLink k x) := by
  refine ⟨live,?_,?_⟩
  · intro j l y a
    rw [returnLink] at a
    split at a
    · cases a
      change zoneSet M A B b (some (x,false)) ⊂ zoneSet M A B b (some (x,true))
      refine ⟨h.inclusion.mpr (first_le _ _),fun e => ?_⟩
      have r := (h.inclusion.mp e).2
      simp [rank] at r
    contradiction
  intro j _ k' _ d y z a r
  rw [returnLink] at a r
  split at a <;> split at r <;> grind

end Grove
end

/-! Write the accounting mass in the register and assemble the top-level dictionary from the completed families. -/
section
variable {o : Board} {K : Type} [Fintype K] [DecidableEq K]
namespace Grove
variable {M : Finset (Fin o.n)} {A B : K → Finset (Fin o.n)} {b : K → Bool} {x y z : K} {i : Fin o.n} 
  {u v w : K × Bool} (h : Grove M A B b)
variable {t : K → Option K} (p : ∀ x, Picks M B b x (t x))
open Skew Skew.Hubs
variable {F : Type} [Field F] {U H : Type} {D : Family F (Fin o.n) U} {R : Hubs D H}
  {S : Set H} {γ : Fin o.n → Bool} {σ : H → Option K} {mode : K → Bool} {k : H} {key : ℕ}
open Wedge Wedge.Recover Recovery.Book
variable [DecidableEq F] {g : Grid F} {r : Register F} {π τ : Fin o.n → ℤ}
  {Q : H → Tagged F (Fin o.n) (Fin r.1.2)}

include h p

theorem top_fit (a : Ready o R S) (mark : marked o = M) (q : Complete R S σ B)
    (m : r.1.1 = 2*M.card+1) (l : r.1.2 ≤ o.n) :
    Fits o r (h.region p none) (refOf (Z:=h.region p none) R S (classLink σ mode)) := by
  have w := h.size p none
  rw [Fintype.card_fin] at w
  have f := h.family (mode:=mode) p q (e:=none) (fun _ _ _ _ => .inl rfl)
  refine ⟨?_,by omega,?_,m.trans w.1.symm,by omega,f.tabulate (reads _ _ _) a⟩
  · rw [h.root_rows p,mark]
    omega
  have := h.root_span p
  omega

theorem top_pages (a : Ready o R S) (mark : marked o = M) (q : Complete R S σ B)
    (m : r.1.1 = 2*M.card+1) (l : r.1.2 ≤ o.n) 
    (odd : ∀ i, τ i % 2 = 1)
    (starsAt : ∀ j ∈ S, Realizes π τ (forget (Q j)) (stars F (R.hub j) {i | R.ofAxis i = j}))
    (av : ∀ j ∈ S, Book.available (Q j) (R.hub j) {i | R.ofAxis i = j} π τ 
      (r.2.2.1 (R.hub j).val) ((classLink σ mode j).map (h.region p)) r.1.1 r.2.2.2 {i | i ≠ 0}) :
    Branches.{1} o g r (h.region p none) R S π τ Q := by
  apply Children.branches
    (f:=refOf (Z:=h.region p none) R S (classLink σ mode))
  refine ⟨h.top_fit p a mark q m l,odd,starsAt,fun u k => ?_⟩
  rw [refOf_tip (Z:=h.region p none) (d:=classLink σ mode) k]
  exact av _ k

end Grove
end

end NR53.Packing
