import NR15.Tier.Front
import NR15.Tier.Tour

/-! Complete one algebraic merge at the first price. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Active.Data
open Finset Factorization Incidence
open scoped Classical
variable {I F : Type} [DecidableEq I] [Field F] [Fintype I]
  {a : Data I F} {S : Finset (Finset I)} {p : ℤ}

omit [Fintype I] in
theorem Front.sep (u : a.Front S p) (c d : ↥S) (n : c ≠ d) : Disjoint c.val d.val :=
  u.disj _ c.property _ d.property (fun e => n (Subtype.ext e))

omit [Fintype I] in
theorem Front.collapse (u : a.Front S p) (x y : Label I) :
    ∑ c : ↥S, a.amount c.val x y =
    a.amount (univ.biUnion (fun c : ↥S => c.val)) x y := by
  rw [amount,sum_biUnion]
  · rfl
  exact fun c _ d _ => u.sep _ _

omit [Fintype I] in
theorem union_eq (S : Finset (Finset I)) :
    univ.biUnion (fun c : ↥S => c.val) = S.biUnion id := by
  ext i
  simp

theorem Front.combine (u : a.Front S p) (h : a.Laws) : a.Ready (S.biUnion id) := by
  let : Nonempty (a.event S p) := u.any
  let : Nonempty ↥S := u.nonempty.to_subtype
  choose s f cert own eq inc using u.adapt h
  choose! owner active first using inc
  let m : Merge (↥S) (a.event S p) I :=
    { col := a.col
      block := Subtype.val
      labels := s
      part := a.contacts p
      edge := fun e => endpoint e.val
      owner := owner
      side := event_endpoint h
      inside := active
      agree := fun c => (cert c).agree
      sep := u.sep
      unique := event_unique h
      total := fun e f => h.ties _ _ (e.property.1.trans f.property.1.symm)
      live := u.more h
      many := u.many }
  have e : m.root = S.biUnion id := union_eq _
  rw [← e]
  refine ⟨m.combined,m.size (fun c => (cert c).number),?_,m.merged_agree,
    m.pay (fun c => (cert c).bound),?_,m.routes (fun c => (cert c).travel)⟩
  · intro x hx
    rcases m.mem_combined.mp hx with ⟨c,q⟩|⟨y,b,rfl⟩
    · exact (cert c).good _ q
    · exact u.good h y b
  · obtain ⟨v,g,j⟩ := m.reassign f own first
    refine ⟨v,g,?_⟩
    funext x y
    rw [j]
    exact (sum_congr rfl (fun c _ =>
      congrFun (congrFun (eq c) x) y)).trans (u.collapse x y)

end NR15.Tier.Active.Data
