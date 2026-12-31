import Rank2.Forest.ExposureFirst

/-! Full comparison strategy from a marked chart. All graph
choices depend on finite transcripts. No field values enter
the static selection of an address. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


def seed (x y r : Fin m) : Claim m :=
  fun _ _ W => Fork W x y r ∧ x ≠ y ∧ x ≠ r ∧ y ≠ r

def start (m : ℕ) : Claim m := fun _ _ W => Marked W

def capacity (m : ℕ) := m*m+(1+(m*m+(m*m+((3*m+5)*m+second m))))

theorem initial (h : Good (part W (Trio x y r))) (hx : Edge W x r)
    (hd : defect W y x ≠ 0) (hr : defect W y r = 0) : seed x y r K W := by
  have hy : Edge W y r := h.boundary (x := 0) (y := 1) (r := 2) hd hx hr
  refine ⟨at_fork h hx hy hd,?_,?_,?_⟩
  · rintro rfl
    exact h.distinct (x := 0) (u := 0) hd rfl
  · rintro rfl
    exact hx (h.alternates.diag 0)
  rintro rfl
  exact hy (h.alternates.diag 1)

namespace Rules
variable (h : Rules G q)
include h

theorem beginFirst (x y r : Fin m) :
    q 0 (m*m+(m*m+((3*m+5)*m+second m))) (seed x y r) := by
  by_cases hn : x ≠ r ∧ y ≠ r
  · apply h.network x r y (fun e => ⟨e.1.left,e.2.1,e.2.2.2⟩)
    intro N
    obtain ⟨T,hT⟩ := two x y
    let B : Crown x y r := ⟨{x,y},by simp,by simp,by simp [hn.1.symm,hn.2.symm],T,N⟩
    refine h.infer ?_ (h.first B m (by omega) (by omega))
    intro K _ W e
    refine ⟨e.2,?_,?_⟩
    · intro j hj
      rcases Set.mem_insert_iff.mp hj with hj|hj
      · subst j; exact e.1.1.left
      have he : j = y := hj
      subst j; exact e.1.1.right
    intro i j hij
    rcases hT hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e.1.1
    exact e.1.1.swap
  exact h.impossible x (fun e => hn e.2.2)

theorem strategy (x₀ : Fin m) : q 0 (capacity m) (start m) := by
  unfold capacity
  have he : Fintype.card (PairAt m) = m*m := by simp [PairAt]
  apply h.known
  conv => arg 2; lhs; rw [←he]
  apply h.inspect (fun p : PairAt m => Tag.large p.1 p.2)
  intro a
  by_cases hs : ∃ y x, a (y,x) = true
  · obtain ⟨y,x,hx⟩ := hs
    let T := {i | a (y,i) = true}
    by_cases hy : y ∈ T
    · apply h.check (Trio y y y)
      exact h.impossible y (fun e => Good.distinct e.2 (x := 0) (u := 0)
        ((e.1.2 (y,y)).mp hy) rfl)
    obtain ⟨u,hu,r,hr,hut⟩ := G.linked.edge (Set.subset_univ T) ⟨x,hx⟩
      (fun h => hy (h.symm ▸ Set.mem_univ _))
    apply h.check (Trio u y r)
    exact h.infer (fun e => initial e.2 (e.1.1.2 hut) ((e.1.2 (y,u)).mp hu)
      (not_not.mp (fun f => hr.2 ((e.1.2 (y,r)).mpr f)))) (h.beginFirst u y r)
  apply h.impossible x₀
  intro K _ W d
  obtain ⟨y,x,hx⟩ := d.1.1
  exact hs ⟨y,x,(d.2 (y,x)).mpr hx⟩

end Rules

theorem capacity_le (m : ℕ) : capacity m ≤ 30*(m+1)^2 := by
  unfold capacity second
  nlinarith

end Rank2.Expose.Play

